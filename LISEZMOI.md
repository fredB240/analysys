# AnalySys : compilation en ligne avec GitHub

Application développée par Frédéric BOUDIE.

1. Créez un dépôt **Public** sur https://github.com/new, par exemple `AnalySys`.
2. **Add file ▸ Upload files** : faites glisser tout le **contenu** de ce dossier (pas le dossier lui-même), y compris `.github` et `exemples`, puis **Commit changes**.
   - Si `.github` ne se dépose pas : **Add file ▸ Create new file**, nommez le fichier `.github/workflows/compiler-exe.yml`, collez le contenu du fichier du même nom, puis **Commit changes**.
3. Onglet **Actions** : l'exécution « Compiler AnalySys.exe » démarre seule. Sinon, ouvrez-la et cliquez sur **Run workflow**.
4. Pastille verte ✓ : ouvrez l'exécution et téléchargez **AnalySys-Windows** en bas de page, rubrique **Artifacts**.
5. Décompressez **tout** le zip dans un dossier, par exemple `C:\AnalySys`, puis lancez `AnalySys.exe`. Gardez le dossier `_internal` à côté.

GitHub ne livre l'exécutable que s'il a réussi son autotest (fenêtre, calculs, exemples, exports, impression).

- **Pastille rouge ✗** : ouvrez l'étape en rouge et copiez les dernières lignes du message.
- **L'exécutable ne démarre pas** : une fenêtre indique la cause, également écrite dans `analysys_erreur.txt`.
- **Windows affiche « Windows a protégé votre ordinateur »** : le programme n'est pas signé. Informations complémentaires ▸ Exécuter quand même.
- **Mettre à jour l'application** : remplacez `analysys_pyside.py` dans le dépôt ; la compilation repart toute seule.
