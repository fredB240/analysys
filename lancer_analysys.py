# -*- coding: utf-8 -*-
"""Point d'entrée d'AnalySys.exe : lance l'application, signale un échec de démarrage
et propose un autotest (AnalySys.exe --autotest)."""
import os
import sys
import tempfile
import traceback


def dossier():
    return os.path.dirname(os.path.abspath(sys.executable if getattr(sys, "frozen", False)
                                           else __file__))


def ecrire(nom, texte):
    """Écrit à côté du programme ou, si c'est interdit, dans le dossier temporaire."""
    for d in (dossier(), tempfile.gettempdir()):
        try:
            c = os.path.join(d, nom)
            with open(c, "w", encoding="utf-8") as f:
                f.write(texte)
            return c
        except OSError:
            pass
    return ""


def config_matplotlib():
    """Cache de polices permanent : sans cela, il serait reconstruit à chaque lancement."""
    d = os.path.join(os.environ.get("LOCALAPPDATA") or os.path.expanduser("~"),
                     "AnalySys", "matplotlib")
    try:
        os.makedirs(d, exist_ok=True)
        os.environ["MPLCONFIGDIR"] = d
    except OSError:
        pass


def autotest():
    """Parcourt les fonctions principales sans intervention ; renvoie le code de sortie."""
    journal, ok = [], True

    def etape(nom, f):
        nonlocal ok
        try:
            r = f()
            journal.append("OK     %s%s" % (nom, " : %s" % r if r else ""))
        except BaseException:
            ok = False
            journal.append("ÉCHEC  %s\n%s" % (nom, traceback.format_exc()))

    tmp = tempfile.mkdtemp(prefix="analysys_")
    chemin = lambda n: os.path.join(tmp, n)
    X = {}

    def charge():
        import analysys_pyside as A
        import matplotlib
        import numpy
        import PySide6
        import scipy
        X["A"] = A
        return "Python %s, PySide6 %s, NumPy %s, SciPy %s, Matplotlib %s" % (
            sys.version.split()[0], PySide6.__version__, numpy.__version__, scipy.__version__,
            matplotlib.__version__)

    def fenetre():
        A = X["A"]
        X["app"] = A.QApplication(sys.argv[:1])
        X["app"].setWindowIcon(A.icone_application())
        tr = A.QTranslator(X["app"])
        assert tr.load("qtbase_fr", A.QLibraryInfo.path(A.QLibraryInfo.LibraryPath.TranslationsPath)), \
            "traduction française de Qt absente"
        X["f"] = A.Fenetre()
        X["f"].show()
        X["app"].processEvents()
        return X["app"].platformName()

    def exemples():
        A, f = X["A"], X["f"]
        for nom in A.EXEMPLES:
            f.sauve = f.vers_projet()
            f.exemple(nom)
            assert f.recalcule(), nom + " : " + f.erreur
            for k in f.cles_onglets:
                f.montre(k)
                X["app"].processEvents()
                f.grab()
        return "%d exemples, tous les onglets" % len(A.EXEMPLES)

    def calcul():
        A = X["A"]
        a = A.Analyse(dict(A.projet_neuf(), G="1/(p(1+p))", K="1"))
        assert a.stable_bf and abs(a.marges["Mp"] - 51.83) < 0.01, a.marges
        assert abs(a.perf["BF"]["D"] - 16.30) < 0.02, a.perf["BF"]
        return "marge de phase 51,83°, dépassement 16,3 %"

    def fichiers():
        A, f = X["A"], X["f"]
        p = f.vers_projet()
        A.projet_enregistrer(p, chemin("t.asys"))
        q = A.projet_ouvrir(chemin("t.asys"))
        assert q["dessin"] == A.dessin_valide(p["dessin"]) and q["G"] == p["G"]
        A.exporter_csv(chemin("t.csv"), f.an, "temps")
        n = A.exporter_pdf(chemin("t.pdf"), f.an)
        for ext in ("png", "svg", "pdf"):
            f.vues["bode"][0].savefig(chemin("b." + ext))
        return "projet, CSV, images et PDF de %d pages" % n

    def impression():
        A, f = X["A"], X["f"]
        p = f.imprimante()
        p.setOutputFormat(A.QPrinter.OutputFormat.PdfFormat)
        p.setOutputFileName(chemin("i.pdf"))
        f.peindre(p, f.images_pages(["temps"]))
        assert os.path.getsize(chemin("i.pdf")) > 10000
        # Sous Windows, l'accès aux imprimantes est intégré à Qt6PrintSupport.dll (aucun module à
        # part). La liste peut être vide sur le serveur de compilation : elle est informative.
        from PySide6.QtPrintSupport import QPrinterInfo
        return "document produit ; imprimantes vues : %s" % (
            ", ".join(QPrinterInfo.availablePrinterNames()) or "aucune")

    def courbes():
        f = X["f"]
        f.montre("temps")
        k = f.an.voir[0]
        f.c_courbes[k].click()
        assert k in f.projet["caches"] and k not in f.an.visibles
        f.c_courbes[k].click()
        assert k not in f.projet["caches"]

    for nom, f in (("Chargement des bibliothèques", charge), ("Fenêtre principale", fenetre),
                   ("Calculs de référence", calcul), ("Exemples", exemples), ("Affichage des courbes", courbes),
                   ("Enregistrement et exports", fichiers), ("Impression", impression)):
        etape(nom, f)
        if not ok:
            break
    journal.append("RÉSULTAT : " + ("OK" if ok else "ÉCHEC"))
    ecrire("analysys_autotest.txt", "\n".join(journal) + "\n")
    import shutil
    shutil.rmtree(tmp, ignore_errors=True)
    return 0 if ok else 1


def main():
    config_matplotlib()
    if "--autotest" in sys.argv:
        code = autotest()
        os._exit(code)
    try:
        import analysys_pyside
        analysys_pyside.main()
    except Exception:
        c = ecrire("analysys_erreur.txt", traceback.format_exc())
        if sys.platform.startswith("win"):
            import ctypes
            ctypes.windll.user32.MessageBoxW(
                None, "AnalySys n'a pas pu démarrer.\n\n%s\n\nDétails : %s" % (
                    traceback.format_exc()[-900:], c), "AnalySys", 0x10)
        else:
            traceback.print_exc()
        sys.exit(1)


if __name__ == "__main__":
    main()
