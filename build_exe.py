# -*- coding: utf-8 -*-
"""Compile AnalySys (version PySide6) avec PyInstaller, puis vérifie l'exécutable.
Résultat : dist/AnalySys/AnalySys.exe"""
import glob
import os
import shutil
import subprocess
import sys

for flux in (sys.stdout, sys.stderr):
    flux.reconfigure(encoding="utf-8", errors="replace")
ICI = os.path.dirname(os.path.abspath(__file__))
os.chdir(ICI)
WIN = sys.platform.startswith("win")
SORTIE = os.path.join("dist", "AnalySys")

for d in ("build", "dist"):
    shutil.rmtree(d, ignore_errors=True)

cmd = [sys.executable, "-m", "PyInstaller", "--noconfirm", "--clean", "--onedir", "--windowed",
       "--noupx", "--name", "AnalySys", "--icon", os.path.join(ICI, "analysys_icone.ico")]
for m in ("PySide6.QtPrintSupport", "matplotlib.backends.backend_qtagg",
          "matplotlib.backends.backend_agg", "matplotlib.backends.backend_pdf",
          "matplotlib.backends.backend_svg", "matplotlib.backends.backend_ps"):
    cmd += ["--hidden-import", m]
# Une seule bibliothèque Qt, et rien d'inutile
for m in ("tkinter", "PyQt5", "PyQt6", "PySide2", "IPython", "pytest", "setuptools",
          "pkg_resources"):
    cmd += ["--exclude-module", m]
if WIN:
    # Bibliothèques Visual C++ : absentes de certains postes
    s32 = os.path.join(os.environ["SystemRoot"], "System32")
    for motif in ("msvcp140*.dll", "vcruntime140*.dll", "concrt140.dll"):
        for f in glob.glob(os.path.join(s32, motif)):
            cmd += ["--add-binary", f + os.pathsep + "."]
subprocess.run(cmd + ["lancer_analysys.py"], check=True)
shutil.copytree("exemples", os.path.join(SORTIE, "exemples"), dirs_exist_ok=True)

print("\n=== Autotest de l'exécutable ===", flush=True)
exe = os.path.join(SORTIE, "AnalySys" + (".exe" if WIN else ""))
rapport = os.path.join(SORTIE, "analysys_autotest.txt")
try:
    code = subprocess.run([exe, "--autotest"], timeout=600).returncode
except subprocess.TimeoutExpired:
    code = "délai dépassé"
texte = open(rapport, encoding="utf-8").read() if os.path.exists(rapport) else "(aucun rapport)"
print(texte)
if code != 0 or not texte.rstrip().endswith("RÉSULTAT : OK"):
    sys.exit("L'autotest a échoué (code %s)." % code)
os.remove(rapport)
print("Compilation réussie :", exe)
