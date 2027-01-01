#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
AnalySys - Analyse temporelle et fréquentielle des systèmes asservis
Version tkinter
Application développée par Frédéric BOUDIE

Installation :  pip install numpy scipy matplotlib
Lancement    :  python analysys_tkinter.py
Nécessite Python 3.9 ou plus récent et matplotlib 3.6 ou plus récent.
"""
import csv
import json
import logging
import math
import os
import re
import sys
import tempfile
import textwrap
from datetime import date
from fractions import Fraction

import matplotlib
import numpy as np
from matplotlib.backends.backend_pdf import PdfPages
from matplotlib.figure import Figure
from matplotlib.patches import Circle, FancyArrowPatch, Rectangle
from scipy.linalg import expm, matrix_balance
from scipy.optimize import brentq, linear_sum_assignment

APP_NOM = "AnalySys"
APP_VERSION = "1.2"
APP_TITRE = "AnalySys - Analyse des systèmes asservis"
A_PROPOS = "Application développée par Frédéric BOUDIE"
EXTENSION = ".asys"

# Icône de l'application (PNG encodé en base64, plusieurs tailles)
ICONES = {
    16: (
        "iVBORw0KGgoAAAANSUhEUgAAABAAAAAQCAYAAAAf8/9hAAACz0lEQVR4Xm2SzWtcVRjGf+85987cO2M6mTYdkRK/0FiS1I1goAgi"
        "VbIQXRTdKO6U2pUu3FkIwYW6dlEKbvwHUgVddGFdpVgpGkWKdKH9sAmWMZPpNHPvuedL7hT8aHzgLF7O+7wfz/sIwPxKbHj542SM"
        "YSl6mxCDgKq//oUAoqLo1Imoizref/ryqlTywMqlVttMrUk+sxxdiVKClkCMQkD+WyPWYUTSDL/bP7fbHB1P2uPshE3ay4fzP+2w"
        "8Or3gaMIbZrK0koMPsq9ZWoE3dq/nN0pT6joyqPV7k7oZkE1ldfRFvrDhTP6me4P+nahtPKljs5o5YvJw5k6VqEYhmjt0SRWJTGi"
        "gk38YNzkpd46b82tcezAT7xw632CBRcU/ao1maSdGhrKAVpFW9bEilAZorN4W/Hq7AU+/v41Bibn9dlv+G0wRSve5r3Dn/PO3Jcc"
        "amxRmTq3JDhDEp2BECmM4rFpy0K3z2c359n6dZpTR85y0z3OB09+Sn83pXQZ7y58xc/9h3hj/W18VZFMKoWAdTn75AbWWTauea6P"
        "nuD53oN88vRHnPnxWU599yJaBRa7m3QaBd4a6hUSnAXvKUyHuYObDE2TzWGDpox48+uXmcmPcXXUpZNuoyTyS79DCNO08wLqFXwt"
        "YlBUlWexu8XV4RTDcaSXjyfibQ1TOnqHYIVaukzMxAvBtu5qUFcJXsAbFg/c4ouNLqEeL60gCCn1Ff4xlJ94KUDUBFeSBFvinCaj"
        "4OGpAd9ef4RQjigp8fFeO9fkODlnmgnRTyYoKMr7wny+QTPZ5kb5HI/OCKlu1rl7ICJY69gZmxB8ObnChVTlr1y5NrSr55fo9Q4x"
        "q0zt+D3kSEQrxZ1xFS5dGaTBuXXhqZXWdObXDPuWC+PIdfm/5L8RQemUVKpzLSPH77aZX2ns71QnRVjyngSJe9vXEImIdkrUxe2B"
        "nObyavUXqmSA8hE8R3IAAAAASUVORK5CYII="
    ),
    32: (
        "iVBORw0KGgoAAAANSUhEUgAAACAAAAAgCAYAAABzenr0AAAHPElEQVR4Xq1Xa4xVVxX+1j77nHNn7mseFMo4ZQhhmAEKkxRS0Yq2"
        "iTE1VatVKolG4yMmJibG8qNG0syM6Q/xR3/aNqb9p8bSNCbGkqZp6yMNotAHiNwyMDIOnWGGeXJf57EfZu07l7nUmMrASk7uOfue"
        "vb+11/rWt/YhNO3ACx6OPqr5cdvw++sIchtB5RQAazRdf+8mjIRnJc+HrFi0nT8/Wphz01uwGgsPW4FRMgOPn9tswuJhwHwO1txJ"
        "gqffulmjABJXQOIPSbT85MSR7ZeamNS86X/87CcRFF4SQbYbSRlGp7AW9tbhnRF5EiIswCTVeSS1R8aODPyZsQnW0pYfj98lPLxD"
        "QnaapJ7GykrfI/L479vkARrbUSJo861Ol4yJhsZ/tnNSgMiSjkaEbO/UUTnVWvv3bg5pXZaQpgrg8BkFMgrCJtefm+P//68mWOMz"
        "hvCzHaTFsMPe9tjJdSn8khCyi3OVGtChBzfgj6Uy/nqxilwgHI1S6yFSAdplDEGGA7fG2FgLIZkXC2HgD0ilMEie7TYqbiyoLaJE"
        "QysNaN45oaYDdAXXcO8dl/DuQj9qKkQoUpgVDt+kEYxmUnYnUTwojdZZEh57ZJkr1nDWeYfahT3WPrrkIo7u+zkGusZwcmYIXzvx"
        "I0Tah0cadk1OWEvCJ5MmOQEornO3W9u8jAG0djkvxz6+v+VlDHS/ByR57L3zLRzq/x2uxT6ESd0cntuc37z/4Nj1tZvvMiYUhHvR"
        "sBOrhIM1gFVIFNAtl/D5nrdg03a8Mr0LKi7i65v/hP7sZdRS4aLEc3lBYVOQTWGMdmO8AR67Ye1WLK0glNKw+sYLxoKsRj0V2FmY"
        "QG9+GpU4j0OnDuL0wma052dxcNObqMYePJuCc8pgldjDUj0AmRRKGczXM1iOfGhtnKM83orF2NKlQDsOsF6AOcD5Z+8qFY2h4kUg"
        "U8XfJ7fj7EwHfnVxL+7ZeAYH+07g2dJ+LEcSZGNUTQH3bRjHdwfewK6OaceRk/N9OHZ5F96e78Ny3AZtCTmfyc484+pSkOAISA4Z"
        "54Tc7pkDnrDYszWL+3unHB9maTs+PtiG12aGMLXYh56uCXx103H8ZuZL6CkCD+SP4Se7XkSQXQa0D5DB7t4z+Pbg65hY7MFEvYDX"
        "Lt+NZ0r7EXoKlh3gCGit4JG4IQLMAa7CvKhgsDANqBBnFnqQQYTxajueG/sYntg3gR/seAOT9m48urWEz65/gWsYr174KJ577z7k"
        "ZQ2fuescHtg4hr7OKfR9pIT+7AJ+eW6fSwPvnrFdCmBEQ9E4BZp9M6hGBpOT4+iSM1CqgFdKIUqLV1DMGDx9Zi++vOkUdvRcwNO7"
        "jyAT1NzcX7zzaRz+20Mu1BzM314YQm9uETs6r7jf03O9UFrDE4zVmgJvNQXsABMwUYSdXQsI26u4dHUj5qIciqGGB+PY/43XD+CZ"
        "+1/EPeunMFVbj6eOfwrP/nMfikEVHq12sflaiFfLW6GMQMZL0Sbjhg5ZLl0mIdf+B1MAg1RZbM1fAYIYY0vdWKxL5P0YygpkRB3/"
        "WirgC7//JrZ0zGG2msdUtYCOsAyrCWmLNEpKUPBikLQwlkWQJZxJSI7okvPGBGySkAnIF3s40DHLrqK02I0ktSDJ9S7AGcxQBGMI"
        "Z2fXwRcaHX4ZWnNYb7SGrjat2VubVaAhlVLwvFUSQhtoYx3Ato45QEuU5jsbYuVEqwHiaoaANpE6OVZ85liB+vAWbgFLKyRkRpJ2"
        "YtIoQ64AQldYxZbCIpBkMLZQhLScO+4Rq8vzXSvYhwO3RkKscMAJUUsEjEasgN7sEnpyZZQrRUwsZxFQAsOKueY23GqNCKwIkYJt"
        "TQE7kBK2dcxDZiJcmNqEqxUfvmAHbrLx/k9rJSErIbfV6ynge4Pdd8wBUuPs1U5UIkJ3W+oq4PbYCglZCRW3RN3oao5GxiCgGIPF"
        "9wEr8faVroZz3B/cWeFWjPuMk7tGSbpe4MLaaKeclVRL5OwsuuUEdJzF8YkiSNcRx8pNuhUjIjQOus0UgHUgrlrlMZ+5BGCMh0+0"
        "vQQvmMH5mT5MRRvQ22kACteOba0Dj1ONWpRy+XKoAWErUllzTio9T0J2cZiNTqlSV6jFBbxLX8H3HtnjlM9w/tcYAG7xmVDiH+Oz"
        "+PWx0zYMAsZZUJJKbsmO/T99XgTZb9m0mmor/PbQQ2cmRdkU4BMLzZqxnTnKESGKFar1OPXCnG+S2vNLf3niO5JDT2ZkxCSVL4K8"
        "TmGStFqDvFYR5NGcy/saN/5flS8IyvND30SVJYIZZWyB4RFafHP039DRw1apOYjQ9wAKRMpaZSVZ693iJYWF+9LyM/xVNA+TPOww"
        "h0dYzfnjdFhgdNQUh3642WZyhwE8BJiNoNtU93zIhZiGoJfJpE8unzhyqYm5Gt0DBzwcPeqKMrfnsXUkgn4i5N2BhYO3FiMWDslF"
        "ULYmGaucemrl83wV6z9D4ZkYZNZ7dQAAAABJRU5ErkJggg=="
    ),
    64: (
        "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"
    ),
    256: (
        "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"
    ),
}

# ============================================================================
#  1. POLYNÔMES EXACTS (listes de Fraction, puissances croissantes)
# ============================================================================


class ErreurSaisie(Exception):
    """Erreur de saisie, avec un message destiné à l'utilisateur."""


ZERO, UN = Fraction(0), Fraction(1)
DEGRE_MAX = 30


def p_net(a):
    a = list(a)
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a or [ZERO]


def p_add(a, b):
    n = max(len(a), len(b))
    return p_net([(a[i] if i < len(a) else ZERO) + (b[i] if i < len(b) else ZERO)
                  for i in range(n)])


def p_mul(*polys):
    r = [UN]
    for b in polys:
        t = [ZERO] * (len(r) + len(b) - 1)
        for i, x in enumerate(r):
            if x:
                for j, y in enumerate(b):
                    t[i + j] += x * y
        r = p_net(t)
    if len(r) - 1 > 2 * DEGRE_MAX:
        raise ErreurSaisie("Degré trop élevé (maximum %d)." % DEGRE_MAX)
    return r


def p_ech(a, k):
    return p_net([x * k for x in a])


def p_divmod(a, b):
    a, b = p_net(a), p_net(b)
    q = [ZERO] * max(1, len(a) - len(b) + 1)
    while len(a) >= len(b) and a != [ZERO]:
        k, d = a[-1] / b[-1], len(a) - len(b)
        q[d] = k
        a = p_net([x - (k * b[i - d] if i >= d else 0) for i, x in enumerate(a)][:-1])
    return p_net(q), a


def p_pgcd(a, b):
    a, b = p_net(a), p_net(b)
    while b != [ZERO]:
        a, b = b, p_divmod(a, b)[1]
        b = p_ech(b, 1 / b[-1]) if b != [ZERO] else b
    return p_ech(a, 1 / a[-1])


def p_simplifie(n, d):
    """Simplification exacte de n/d."""
    n, d = p_net(n), p_net(d)
    if d == [ZERO]:
        raise ErreurSaisie("Division par zéro dans une fonction de transfert.")
    if n == [ZERO]:
        return [ZERO], [UN]
    g = p_pgcd(n, d)
    if len(g) > 1:
        n, d = p_divmod(n, g)[0], p_divmod(d, g)[0]
    return n, d


def p_racines(a):
    """Racines complexes ; les racines nulles sont extraites exactement."""
    a = p_net(a)
    nz = 0
    while nz < len(a) - 1 and a[nz] == 0:
        nz += 1
    b = a[nz:]
    if len(b) == 1:
        return np.zeros(nz, complex)
    # Mise à l'échelle pour un meilleur conditionnement
    f = np.array([float(x / b[-1]) for x in b])
    w0 = abs(f[0]) ** (1.0 / (len(b) - 1))
    g = np.array([c * w0 ** (i - len(b) + 1) for i, c in enumerate(f)])
    r = np.roots(g[::-1]) * w0
    return np.concatenate([np.zeros(nz, complex), r.astype(complex)])


def p_val(a, x):
    return np.polyval(np.array([float(c) for c in a[::-1]]), x)


# ============================================================================
#  2. ANALYSEUR D'EXPRESSIONS (sans eval : aucun code n'est exécuté)
# ============================================================================

_JETON = re.compile(
    r"\s*(?:(\d+(?:[.,]\d*)?(?:[eE][+-]?\d+)?|[.,]\d+(?:[eE][+-]?\d+)?)"
    r"|([^\W\d]\w*)|(\*\*|[-+*/^()\[\]]))", re.UNICODE)


class Analyseur:
    """Grammaire : somme / produit (éventuellement implicite) / puissance.
    Renvoie un couple (numérateur, dénominateur) exact."""

    def __init__(self, texte, noms):
        t = (texte or "").strip().replace("²", "^2").replace("³", "^3")
        t = t.replace("×", "*").replace("·", "*").replace("−", "-").replace("÷", "/")
        if not t:
            raise ErreurSaisie("Expression vide.")
        if len(t) > 2000:
            raise ErreurSaisie("Expression trop longue.")
        self.noms, self.j, self.i, self.prof = noms, [], 0, 0
        pos = 0
        while pos < len(t):
            if not t[pos:].strip():
                break
            if t[pos:].lstrip().startswith("["):
                fin = t.find("]", pos)
                if fin < 0:
                    raise ErreurSaisie("Crochet « ] » manquant.")
                self.j.append(("poly", t[pos:].lstrip()[1:fin - pos - (
                    len(t[pos:]) - len(t[pos:].lstrip()))]))
                pos = fin + 1
                continue
            m = _JETON.match(t, pos)
            if not m or m.group(3) == "]":
                raise ErreurSaisie("Caractère inattendu : « %s »." % t[pos:].strip()[0])
            if m.group(1):
                self.j.append(("nb", m.group(1)))
            elif m.group(2):
                self.j.append(("nom", m.group(2)))
            else:
                self.j.append(("op", "^" if m.group(3) == "**" else m.group(3)))
            pos = m.end()

    @staticmethod
    def nombre(s):
        s = s.replace(",", ".")
        m = re.search(r"[eE]([+-]?\d+)$", s)
        if m and abs(int(m.group(1)[:6])) > 30:
            raise ErreurSaisie("Exposant trop grand : %s." % s)
        if len(s) > 40:
            raise ErreurSaisie("Nombre trop long.")
        try:
            return Fraction(s if not s.startswith(".") else "0" + s)
        except ValueError:
            return Fraction(repr(float(s)))

    def vu(self):
        return self.j[self.i] if self.i < len(self.j) else ("fin", "")

    def analyse(self):
        r = self.somme()
        if self.vu()[0] != "fin":
            raise ErreurSaisie("Élément inattendu : « %s »." % self.vu()[1])
        if max(len(r[0]), len(r[1])) - 1 > DEGRE_MAX:
            raise ErreurSaisie("Degré trop élevé (maximum %d)." % DEGRE_MAX)
        return r

    def somme(self):
        self.prof += 1
        if self.prof > 60:
            raise ErreurSaisie("Trop de parenthèses imbriquées.")
        r = self.produit()
        while self.vu() in (("op", "+"), ("op", "-")):
            sg = self.vu()[1]
            self.i += 1
            b = self.produit()
            nb = b[0] if sg == "+" else p_ech(b[0], Fraction(-1))
            r = p_simplifie(p_add(p_mul(r[0], b[1]), p_mul(nb, r[1])), p_mul(r[1], b[1]))
        self.prof -= 1
        return r

    def produit(self):
        r = self.signe()
        while True:
            k, v = self.vu()
            if k == "op" and v in "*/":
                self.i += 1
                b = self.signe()
                if v == "/":
                    b = (b[1], b[0])
            elif k in ("nb", "nom", "poly") or (k, v) == ("op", "("):
                b = self.puissance()
            else:
                return r
            r = p_simplifie(p_mul(r[0], b[0]), p_mul(r[1], b[1]))

    def signe(self):
        neg = False
        while self.vu() in (("op", "+"), ("op", "-")):
            neg ^= self.vu()[1] == "-"
            self.i += 1
        r = self.puissance()
        return (p_ech(r[0], Fraction(-1)), r[1]) if neg else r

    def puissance(self):
        r = self.atome()
        if self.vu() == ("op", "^"):
            self.i += 1
            e = self.signe()
            if len(e[0]) > 1 or len(e[1]) > 1 or (e[0][0] / e[1][0]).denominator != 1:
                raise ErreurSaisie("L'exposant doit être un nombre entier.")
            n = int(e[0][0] / e[1][0])
            if abs(n) > 20:
                raise ErreurSaisie("Exposant trop grand (maximum 20).")
            if n < 0:
                r, n = (r[1], r[0]), -n
            r = p_simplifie(p_mul(*[r[0]] * n), p_mul(*[r[1]] * n))
        return r

    def atome(self):
        k, v = self.vu()
        self.i += 1
        if k == "nb":
            return [self.nombre(v)], [UN]
        if k == "nom":
            if v in ("p", "s"):
                return [ZERO, UN], [UN]
            if v in self.noms:
                return self.noms[v]
            if v == "pi":
                return [Fraction(repr(math.pi))], [UN]
            aide = ""
            if len(v) > 1 and v[-1] in "ps":
                aide = " Pour un produit, écrivez « %s*%s »." % (v[:-1], v[-1])
            raise ErreurSaisie("Paramètre inconnu : « %s ».%s" % (v, aide))
        if k == "poly":
            c = re.split(r"[\s;]+", v.strip()) if re.search(r"[\s;]", v.strip()) \
                else v.strip().split(",")
            try:
                c = [Fraction(x.strip(",").replace(",", ".")) for x in c if x.strip(",")]
            except (ValueError, ZeroDivisionError):
                raise ErreurSaisie("Liste de coefficients invalide : [%s]." % v)
            if not c:
                raise ErreurSaisie("Liste de coefficients vide.")
            return p_net(c[::-1]), [UN]
        if (k, v) == ("op", "("):
            r = self.somme()
            if self.vu() != ("op", ")"):
                raise ErreurSaisie("Parenthèse « ) » manquante.")
            self.i += 1
            return r
        raise ErreurSaisie("Expression incomplète." if k == "fin"
                           else "Élément inattendu : « %s »." % v)


def lire_parametres(texte):
    """« K=2; T=0.1 » -> dictionnaire de fractions rationnelles."""
    noms = {}
    for bout in re.split(r"[;\n]+", texte or ""):
        if not bout.strip():
            continue
        if "=" not in bout:
            raise ErreurSaisie("Paramètre mal écrit : « %s » (attendu nom=valeur)." % bout.strip())
        nom, val = [x.strip() for x in bout.split("=", 1)]
        if not re.fullmatch(r"[^\W\d]\w*", nom) or nom in ("p", "s"):
            raise ErreurSaisie("Nom de paramètre invalide : « %s »." % nom)
        noms[nom] = Analyseur(val, noms).analyse()
    return noms


def lire_ft(texte, noms=None, quoi=""):
    try:
        return Analyseur(texte, noms or {}).analyse()
    except ErreurSaisie as e:
        raise ErreurSaisie("%s%s" % (quoi + " : " if quoi else "", e))


def lire_nb(texte, noms=None, quoi="", mini=None, strict=False):
    n, d = lire_ft(str(texte), noms, quoi)
    if len(n) > 1 or len(d) > 1:
        raise ErreurSaisie("%s : un nombre est attendu." % quoi)
    v = n[0] / d[0]
    if mini is not None and (v < mini or (strict and v == mini)):
        raise ErreurSaisie("%s doit être %s à %s." % (
            quoi, "strictement supérieur" if strict else "supérieur ou égal", mini))
    return v


# ============================================================================
#  3. PROJET (données enregistrées) ET CORRECTEURS
# ============================================================================

# type -> liste (clé, libellé, valeur par défaut)
CORRECTEURS = {
    "Proportionnel": [],
    "PI": [("Ti", "Ti (s)", "0.5")],
    "PD": [("Td", "Td (s)", "0.1"), ("N", "Filtre N (0 = idéal)", "10")],
    "PID": [("Ti", "Ti (s)", "0.5"), ("Td", "Td (s)", "0.1"),
            ("N", "Filtre N (0 = idéal)", "10")],
    "Avance de phase": [("a", "a (> 1)", "4"), ("T", "T (s)", "0.05")],
    "Retard de phase": [("b", "b (> 1)", "10"), ("T", "T (s)", "1")],
    "Libre": [("C", "C(p) / K", "(1+0.5p)/(1+0.05p)")],
}
FORMULES = {
    "Proportionnel": "C(p) = K",
    "PI": "C(p) = K (1 + 1/(Ti p))",
    "PD": "C(p) = K (1 + Td p/(1 + (Td/N) p))",
    "PID": "C(p) = K (1 + 1/(Ti p) + Td p/(1 + (Td/N) p))",
    "Avance de phase": "C(p) = K (1 + a T p)/(1 + T p)",
    "Retard de phase": "C(p) = K (1 + T p)/(1 + b T p)",
    "Libre": "C(p) = K × expression",
}
STRUCTURES = {"standard": "Boucle standard C, G, H", "dessin": "Schéma dessiné"}
SIGNAUX = ["Échelon", "Impulsion", "Rampe", "Sinus", "Carré"]

# clé -> (libellé court, description, couleur)
SYSTEMES = {
    "BF": ("BF", "Boucle fermée S/E", "#257de0"),
    "BO": ("BO", "Boucle ouverte C·G·H", "#f47230"),
    "G": ("G", "Procédé seul", "#00b894"),
    "ERR": ("Écart", "Écart ε/E", "#f2a600"),
    "CMD": ("Commande", "Commande U/E", "#ee7fac"),
    "PERT": ("Perturbation", "Rejet de perturbation S/D", "#008a17"),
}
STYLES_REF = [("#6a4ce2", (0, (6, 2))), ("#ec4647", (0, (3, 1.5))),
              ("#555555", (0, (6, 2, 1, 2)))]
ENCRE, ENCRE2, GRILLE = "#222222", "#666666", "#dddddd"


def projet_neuf():
    return {
        "titre": "Sans titre", "auteur": "", "date": date.today().strftime("%d/%m/%Y"),
        "G": "2/((1+0.5p)(1+0.1p))", "retard": "0", "H": "1", "params": "",
        "type": "Proportionnel", "corr": {}, "K": "5",
        "voir": ["BF"],
        "signal": "Échelon", "amp": "1", "omega": "5",
        "pert": False, "pert_amp": "0.5", "pert_t": "2",
        "tmax": "", "wmin": "", "wmax": "",
        "asymptotes": True, "hz": False, "reperes": True, "pade": 4, "var": "p",
        "notes": "", "refs": [], "mesures": None, "caches": [],
        "mode": "standard", "dessin": {"blocs": [], "liens": [], "coupure": None},
    }


def projet_valide(d):
    """Vérifie un projet lu sur disque : seules les clés connues, du bon type."""
    if not isinstance(d, dict) or d.get("format") != "analysys":
        raise ErreurSaisie("Ce fichier n'est pas un projet %s." % APP_NOM)
    base = projet_neuf()
    base["voir"] = ["BF"]
    for k, v in base.items():
        x = d.get(k, v)
        if k == "mesures":
            ok = x is None or (isinstance(x, dict) and _mesures_ok(x))
        elif isinstance(v, bool) or isinstance(v, str):
            ok = isinstance(x, type(v))
        elif isinstance(v, int):
            ok = isinstance(x, int) and 1 <= x <= 8
        else:
            ok = isinstance(x, type(v))
        if ok:
            base[k] = x
    base["voir"] = [k for k in SYSTEMES if k in base["voir"]]
    base["caches"] = [k for k in base["caches"] if isinstance(k, str)]
    base["corr"] = {str(k): str(v) for k, v in base["corr"].items()}
    if base["type"] not in CORRECTEURS:
        base["type"] = "Proportionnel"
    if base["signal"] not in SIGNAUX:
        base["signal"] = SIGNAUX[0]
    if base["mode"] not in STRUCTURES:
        base["mode"] = "standard"
    base["dessin"] = dessin_valide(base["dessin"])
    if base["var"] not in ("p", "s"):
        base["var"] = "p"
    base["refs"] = [r for r in base["refs"] if isinstance(r, dict)
                    and isinstance(r.get("nom"), str)
                    and isinstance(r.get("projet"), dict)][:len(STYLES_REF)]
    return base


def _mesures_ok(m):
    try:
        t, y = np.array(m["t"], float), np.array(m["y"], float)
        return t.ndim == 1 and t.shape == y.shape and len(t) > 0 and \
            bool(np.all(np.isfinite(t)) and np.all(np.isfinite(y)))
    except (KeyError, TypeError, ValueError):
        return False


def projet_enregistrer(projet, chemin):
    d = dict(projet, format="analysys", version=APP_VERSION)
    tmp = chemin + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(d, f, ensure_ascii=False, indent=1)
    os.replace(tmp, chemin)


def projet_ouvrir(chemin):
    try:
        with open(chemin, encoding="utf-8") as f:
            return projet_valide(json.load(f))
    except (ValueError, UnicodeDecodeError):
        raise ErreurSaisie("Fichier illisible ou endommagé.")


CLES_SYSTEME = ("G", "retard", "H", "params", "type", "corr", "K", "pade", "mode", "dessin")

EXEMPLES = {
    "Premier ordre": {"G": "3/(1+0.5p)", "K": "1"},
    "Second ordre peu amorti": {"G": "1/(1+0.2p/5+p^2/25)", "K": "1", "voir": ["G"]},
    "Moteur à courant continu (position)": {
        "G": "Km/(p(1+Tm*p)(1+Te*p))", "params": "Km=2; Tm=0.2; Te=0.01", "K": "2"},
    "Correction PI d'un second ordre": {
        "G": "2/((1+0.5p)(1+0.1p))", "type": "PI", "corr": {"Ti": "0.5"}, "K": "1.5",
        "pert": True, "pert_t": "2"},
    "Four avec retard pur + PID": {
        "G": "1.2/((1+20p)(1+5p))", "retard": "3", "type": "PID",
        "corr": {"Ti": "22", "Td": "3.5", "N": "10"}, "K": "3"},
    "Système instable stabilisé (PD)": {
        "G": "1/(p^2-4)", "type": "PD", "corr": {"Td": "0.5", "N": "20"}, "K": "15"},
    "Zéro à partie réelle positive": {"G": "(1-0.3p)/((1+p)(1+0.4p))", "K": "1.5"},
    "Retour non unitaire (capteur)": {
        "G": "50/(p(1+0.1p))", "H": "0.1/(1+0.01p)", "K": "1"},
}


def correcteur(projet, noms):
    """Fraction rationnelle exacte du correcteur, gain K compris."""
    K = lire_nb(projet["K"], noms, "Gain K")
    if K == 0:
        raise ErreurSaisie("Le gain K doit être non nul.")
    typ = projet["type"]
    val = {c: projet["corr"].get(c, d) for c, _, d in CORRECTEURS[typ]}
    if typ == "Libre":
        n, d = lire_ft(val["C"], noms, "Correcteur C")
        return p_ech(n, K), d
    v = {c: lire_nb(x, noms, c, 0, c != "N") for c, x in val.items()}
    un = [UN]
    n, d = un, un
    if typ in ("PI", "PID"):
        n, d = [UN, v["Ti"]], [ZERO, v["Ti"]]
    if typ in ("PD", "PID"):
        fil = [UN, v["Td"] / v["N"]] if v["N"] else un
        n, d = p_add(p_mul(n, fil), p_mul([ZERO, v["Td"]], d)), p_mul(d, fil)
    if typ == "Avance de phase":
        if v["a"] <= 1:
            raise ErreurSaisie("Avance de phase : a doit être supérieur à 1.")
        n, d = [UN, v["a"] * v["T"]], [UN, v["T"]]
    if typ == "Retard de phase":
        if v["b"] <= 1:
            raise ErreurSaisie("Retard de phase : b doit être supérieur à 1.")
        n, d = [UN, v["T"]], [UN, v["b"] * v["T"]]
    return p_simplifie(p_ech(n, K), d)


# ============================================================================
#  4. SYSTÈME LINÉAIRE : réponses temporelle et fréquentielle
# ============================================================================


class Systeme:
    """n(p)/d(p) · exp(-retard·p). `freq` remplace la réponse harmonique
    lorsqu'une expression exacte est disponible (boucle avec retard)."""

    def __init__(self, cle, n, d, retard=0.0, freq=None):
        self.cle, self.retard = cle, float(retard)
        self.n, self.d = p_simplifie(n, d)
        self.poles, self.zeros = p_racines(self.d), p_racines(self.n)
        if self.n == [ZERO]:
            self.zeros = np.zeros(0, complex)
        self._freq = freq
        self.impropre = len(self.n) > len(self.d)
        self._ss = None
        for x in self.n + self.d:
            float(x)

    # ---- caractéristiques statiques -----------------------------------------
    @property
    def bas(self):
        """(gain, exposant) de l'équivalent K·p^m en basse fréquence."""
        i = next((k for k, x in enumerate(self.n) if x), 0)
        j = next(k for k, x in enumerate(self.d) if x)
        return float(self.n[i] / self.d[j]), i - j

    @property
    def classe(self):
        return max(0, -self.bas[1])

    @property
    def gain_statique(self):
        k, m = self.bas
        return k if m == 0 else (0.0 if m > 0 or k == 0 else math.inf)

    @property
    def stable(self):
        return routh(self.d)["stable"]

    # ---- fréquentiel ---------------------------------------------------------
    def H(self, w):
        w = np.asarray(w, float)
        jw = 1j * w
        with np.errstate(all="ignore"):
            if self._freq is not None:
                h = self._freq(jw)
            else:
                h = p_val(self.n, jw) / p_val(self.d, jw) * np.exp(-jw * self.retard)
        return h

    def _phase_rat(self, w):
        """Phase continue (degrés) obtenue racine par racine."""
        w = np.asarray(w, float)
        k, m = self.bas
        ph = np.full(w.shape, 90.0 * m + (-180.0 if k < 0 else 0.0))
        for racines, sg in ((self.zeros, 1), (self.poles, -1)):
            for r in racines:
                if r == 0:
                    continue
                a, b = r.real, r.imag
                if abs(a) < 1e-8 * abs(r):
                    a, cote = 0.0, 1
                else:
                    cote = 1 if a < 0 else -1
                ang = np.arctan2(w - b, abs(a)) - math.atan2(-b, abs(a))
                ph = ph + sg * cote * np.degrees(ang)
        return ph

    def phase(self, w):
        w = np.asarray(w, float)
        if self._freq is None:
            return self._phase_rat(w) - np.degrees(w * self.retard)
        h = self.H(w)
        ph = np.degrees(np.unwrap(np.angle(h)))
        cible = float(self._phase_rat(w[:1])[0] - math.degrees(w[0] * self.retard))
        return ph + 360.0 * round((cible - ph[0]) / 360.0)

    # ---- temporel ------------------------------------------------------------
    def _etat(self):
        if self._ss is None:
            n = len(self.d) - 1
            if n == 0:
                self._ss = (np.zeros((0, 0)), np.zeros(0), np.zeros(0),
                            float(self.n[0] / self.d[0]), 1.0)
                return self._ss
            nz = [abs(x) for x in self.poles if x != 0]
            w0 = float(np.exp(np.mean(np.log(nz)))) if nz else 1.0
            an = float(self.d[-1])
            a = np.array([float(c) / an * w0 ** (i - n) for i, c in enumerate(self.d)])
            b = np.array([float(self.n[i]) / an * w0 ** (i - n) if i < len(self.n) else 0.0
                          for i in range(n + 1)])
            D = b[n]
            A = np.zeros((n, n))
            A[:-1, 1:] = np.eye(n - 1)
            A[-1] = -a[:n]
            B = np.zeros(n)
            B[-1] = 1.0
            C = b[:n] - D * a[:n]
            Ab, (ech, perm) = matrix_balance(A, permute=False, separate=True)
            self._ss = (Ab, B / ech, C * ech, D, w0)
        return self._ss

    def simule(self, t, u, impulsion=0.0, bloqueur=False):
        """Réponse sur la grille régulière t (discrétisation exacte)."""
        if self.impropre:
            return None
        A, B, C, D, w0 = self._etat()
        n, N = len(B), len(t)
        y = D * u
        if n:
            dt = (t[1] - t[0]) * w0
            M = np.zeros((n + 2, n + 2))
            M[:n, :n], M[:n, n], M[n, n + 1] = A * dt, B * dt, 1.0
            E = expm(M)
            Ad, B1 = E[:n, :n], E[:n, n + 1]
            B0 = E[:n, n] - B1
            if bloqueur:
                B0, B1 = B0 + B1, np.zeros(n)
            X = np.empty((N, n))
            x = B * impulsion * w0
            for k in range(N):
                X[k] = x
                if k < N - 1:
                    x = Ad @ x + B0 * u[k] + B1 * u[k + 1]
            with np.errstate(all="ignore"):
                y = y + X @ C
        if self.retard > 0:
            r = np.interp(t - self.retard, t, y)
            r[t < self.retard] = 0.0
            y = r
        return np.where(np.isfinite(y), y, np.nan)

    def horizon(self):
        """Durée de simulation adaptée aux pôles."""
        T = 0.0
        ech = [abs(x) for x in np.concatenate([self.poles, self.zeros]) if x != 0]
        for x in self.poles:
            if x == 0:
                continue
            if x.real > 1e-7 * abs(x):
                return 6.0 / max(q.real for q in self.poles) + self.retard
            if abs(x.real) <= 1e-7 * abs(x):
                T = max(T, 10 * 2 * math.pi / abs(x))
            else:
                T = max(T, 10.0 / abs(x.real))
        if T == 0:
            T = 10.0 / min(ech) if ech else 10.0
        return T + 2 * self.retard

    def performances(self):
        """Indicateurs de la réponse à l'échelon unitaire (système stable)."""
        if self.impropre or not self.stable:
            return None
        vf = self.gain_statique
        if vf == 0 or not math.isfinite(vf):
            return None
        r = {"vf": vf}
        T = self.horizon()
        for passe in range(2):
            t = np.linspace(0, T, 5001)
            y = self.simule(t, np.ones_like(t)) / vf
            for nom, b in (("tr5", 0.05), ("tr2", 0.02)):
                hors = np.nonzero(np.abs(y - 1) > b)[0]
                if len(hors) == 0:
                    r[nom] = 0.0
                elif hors[-1] >= len(t) - 1:
                    r[nom] = None
                else:
                    i = hors[-1]
                    lim = 1 + math.copysign(b, y[i] - 1)
                    r[nom] = t[i] + (t[1] - t[0]) * min(1, abs((y[i] - lim) / (
                        (y[i] - y[i + 1]) or 1)))
            t10, t90 = (np.argmax(y >= s) if np.any(y >= s) else None for s in (0.1, 0.9))
            r["tm"] = t[t90] - t[t10] if t10 is not None and t90 is not None else None
            i = int(np.argmax(y))
            dep = (y[i] - 1) * 100
            r["D"], r["tp"] = (dep, t[i]) if dep > 0.05 else (0.0, None)
            r["ymax"] = y[i] * vf
            if passe == 0:
                if r["tr2"] and r["tr2"] < T / 20 and r["tr2"] > 0:
                    T = 4 * r["tr2"] + 2 * self.retard
                else:
                    break
        return r


def pade(T, n):
    """Approximant de Padé d'ordre n de exp(-T·p), exact en fractions."""
    if T == 0:
        return [UN], [UN]
    c = [Fraction(math.factorial(2 * n - k) * math.factorial(n),
                  math.factorial(2 * n) * math.factorial(k) * math.factorial(n - k))
         for k in range(n + 1)]
    return [x * (-T) ** k for k, x in enumerate(c)], [x * T ** k for k, x in enumerate(c)]


def routh(d):
    """Tableau de Routh en arithmétique exacte."""
    a = p_net(d)[::-1]
    n = len(a) - 1
    larg = n // 2 + 1
    ligne = lambda x: (list(x) + [ZERO] * larg)[:larg]
    L, notes = [ligne(a[0::2])], []
    if n:
        L.append(ligne(a[1::2]))
    regulier = True
    eps = Fraction(1, 10 ** 12)
    epsilons = set()
    for i in range(1, n + 1):
        if all(x == 0 for x in L[i]):
            deg = n - i + 1
            L[i] = ligne([x * (deg - 2 * k) for k, x in enumerate(L[i - 1]) if deg - 2 * k > 0])
            notes.append("Ligne p^%d nulle : remplacée par la dérivée du polynôme auxiliaire "
                         "(racines symétriques par rapport à l'origine)." % (n - i))
            regulier = False
        if L[i][0] == 0:
            L[i][0] = eps
            epsilons.add(i)
            regulier = False
            notes.append("Premier terme nul en p^%d : remplacé par ε > 0." % (n - i))
        if i < n:
            h, b = L[i - 1], L[i]
            L.append(ligne([(b[0] * h[k + 1] - h[0] * b[k + 1]) / b[0]
                            for k in range(larg - 1)]))
    col = [x[0] for x in L]
    chg = sum(1 for x, y in zip(col, col[1:]) if (x > 0) != (y > 0))
    return {"n": n, "lignes": L, "changements": chg, "notes": notes, "eps": epsilons,
            "stable": regulier and chg == 0}


# ============================================================================
#  5. ANALYSE COMPLÈTE D'UN PROJET
# ============================================================================


def _joli(x):
    """Arrondi supérieur à une valeur « ronde »."""
    if not (x > 0 and math.isfinite(x)):
        return 1.0
    e = 10.0 ** math.floor(math.log10(x))
    for m in (1, 1.5, 2, 2.5, 3, 4, 5, 6, 8, 10):
        if m * e >= x * 0.999:
            return m * e
    return 10 * e


class Analyse:
    def __init__(self, projet, avec_refs=True):
        self.p = projet
        try:
            self._calcule(avec_refs)
        except (ArithmeticError, np.linalg.LinAlgError, RecursionError):
            raise ErreurSaisie("Calcul impossible : valeurs trop grandes ou système dégénéré.")

    def _calcule(self, avec_refs):
        p = self.p
        noms = lire_parametres(p["params"])
        # Libellés des courbes ; un schéma dessiné peut les remplacer
        self.infos = dict(SYSTEMES)
        self.coupure, self.boucle, self.nom_K = None, True, "K"
        self.amp = float(lire_nb(p["amp"], noms, "Amplitude"))
        self.omega = float(lire_nb(p["omega"], noms, "Pulsation", 0, True))
        self.pert_amp = float(lire_nb(p["pert_amp"], noms, "Amplitude de perturbation"))
        self.pert_t = float(lire_nb(p["pert_t"], noms, "Instant de perturbation", 0))
        lim = {k: float(lire_nb(p[k], noms, q, 0, True)) if p[k].strip() else None
               for k, q in (("tmax", "Durée"), ("wmin", "ω min"), ("wmax", "ω max"))}
        if lim["wmin"] and lim["wmax"] and lim["wmin"] >= lim["wmax"]:
            raise ErreurSaisie("ω min doit être inférieure à ω max.")

        if p["mode"] == "dessin":
            self._construit_dessin(noms)
        else:
            self._construit_standard(noms)
        T = self.T
        self.voir = [k for k in SYSTEMES if k in p["voir"] and k in self.sys]
        # Courbes affichées dans l'onglet Temporel
        self.visibles = [k for k in self.voir if k not in p["caches"]]
        # La commande de la boucle standard a son propre graphique temporel
        self.cmd_a_part = (p["mode"] != "dessin" and "CMD" in self.visibles
                           and len(self.visibles) > 1)

        # Stabilité : polynômes caractéristiques NON simplifiés (modes cachés vus)
        self.routh_bf, self.routh_bo = routh(self.delta), routh(self.delta_bo)
        self.poles_bf = p_racines(self.delta)
        self.poles_bo = p_racines(self.delta_bo)
        self.stable_bf, self.stable_bo = self.routh_bf["stable"], self.routh_bo["stable"]
        nc = len(p_net(self.delta)) - len(self.BF.d)
        self.modes_caches = nc if T == 0 else 0

        # Domaine fréquentiel
        d0 = p_add(self.BO.d, self.BO.n)
        car = [abs(x) for x in np.concatenate([
            self.BO.poles, self.BO.zeros, p_racines(d0) if d0 != [ZERO] else []]) if abs(x) > 0]
        if T:
            car.append(1 / self.T)
        car = car or [1.0]
        lo = 10.0 ** (math.floor(math.log10(min(car)) + 1e-9) - 1)
        hi = 10.0 ** (math.ceil(math.log10(max(car)) - 1e-9) + 1)
        self.lo, self.hi = lo, hi
        self.wmin, self.wmax = lim["wmin"] or lo, lim["wmax"] or hi
        if self.wmin >= self.wmax:
            self.wmin, self.wmax = (self.wmin, self.wmin * 1e3) if lim["wmin"] else (
                self.wmax / 1e3, self.wmax)
        self.w = self.grille(self.wmin, self.wmax, 1500)
        self.marges = self._marges()
        self.freq_bf = self._freq_bf()
        cles = [k for k in self.sys if k != "PERT"] if p["mode"] == "dessin" else ("BF", "BO", "G")
        self.perf = {k: self.sys[k].performances() for k in cles}
        if not self.stable_bf:
            self.perf["BF"] = None
        self.erreurs = self._erreurs()
        self.tmax = lim["tmax"] or self._tmax_auto()
        self.refs = []
        if avec_refs:
            for i, r in enumerate(p["refs"]):
                q = dict(p, refs=[])
                q.update({k: r["projet"][k] for k in CLES_SYSTEME if k in r["projet"]})
                try:
                    a = Analyse(projet_valide(dict(q, format="analysys")), False)
                    self.refs.append((r["nom"], a) + STYLES_REF[i % len(STYLES_REF)])
                except ErreurSaisie:
                    pass

    def _construit_standard(self, noms):
        """Boucle C, G, H : calcul de toutes les fonctions de transfert utiles."""
        p = self.p
        nG, dG = lire_ft(p["G"], noms, "Procédé G")
        nH, dH = lire_ft(p["H"], noms, "Retour H")
        nC, dC = correcteur(p, noms)
        if nG == [ZERO]:
            raise ErreurSaisie("Procédé G : la fonction de transfert est nulle.")
        self.K = float(lire_nb(p["K"], noms, "Gain K"))
        T = lire_nb(p["retard"], noms, "Retard", 0)
        self.T = float(T)
        Pn, Pd = pade(T, p["pade"])
        self.delta = p_add(p_mul(dC, dG, dH, Pd), p_mul(nC, nG, nH, Pn))
        self.delta_bo = p_mul(dC, dG, dH)
        if self.delta == [ZERO]:
            raise ErreurSaisie("Boucle singulière : 1 + C·G·H est nul.")
        self.C, self.G0 = Systeme("C", nC, dC), Systeme("G", nG, dG)
        self.Hr = Systeme("H", nH, dH)
        self.G = Systeme("G", nG, dG, T)
        nL, dL = p_mul(nC, nG, nH), p_mul(dC, dG, dH)
        self.BO = Systeme("BO", nL, dL, T)
        C, G, L = self.C.H, self.G.H, self.BO.H
        im = lambda f: (lambda jw: f(jw.imag)) if T else None
        self.BF = Systeme("BF", p_mul(nC, nG, dH, Pd), self.delta, T,
                          im(lambda w: C(w) * G(w) / (1 + L(w))))
        self.ERR = Systeme("ERR", p_mul(dC, dG, dH, Pd), self.delta, 0,
                           im(lambda w: 1 / (1 + L(w))))
        self.CMD = Systeme("CMD", p_mul(nC, dG, dH, Pd), self.delta, 0,
                           im(lambda w: C(w) / (1 + L(w))))
        self.PERT = Systeme("PERT", p_mul(nG, dC, dH, Pd), self.delta, T,
                            im(lambda w: G(w) / (1 + L(w))))
        self.sys = {k: getattr(self, k) for k in SYSTEMES}
        self.ecart = self.ERR
        # Effet de D : ε/D = -G·H/(1+L) ; U/D = -C·G·H/(1+L)
        self.sys_pert = {"BF": self.PERT}
        for k in ("ERR", "CMD"):
            n = p_mul(self.PERT.n, nH, nC if k == "CMD" else [UN], [Fraction(-1)])
            d = p_mul(self.PERT.d, dH, dC if k == "CMD" else [UN])
            self.sys_pert[k] = Systeme(k, n, d, T)

    def _construit_dessin(self, noms):
        """Schéma dessiné : mise en équations de la structure, quelle qu'elle soit."""
        p, o = self.p, self.p["pade"]
        q = Equations(p["dessin"], p, noms)
        self.BF, self.delta = q.transfert("BF", q.E, q.S, ordre=o)
        if self.BF.n == [ZERO]:
            raise ErreurSchema("la sortie S ne dépend pas de l'entrée E. Vérifiez les liaisons.",
                               q.S)
        amont = q.amont(q.S)
        self.T = float(sum((q.ft(i)[2] for i in amont if q.B[i]["type"] == "ret"), ZERO))
        self.coupure, _ = q.coupure(p["dessin"].get("coupure"))
        self.boucle = self.coupure is not None
        self.C = Systeme("C", *correcteur(p, noms)) if q.C in amont else None
        self.sys = {"BF": self.BF}
        if self.boucle:
            vers, port = self.coupure
            de = q.source(vers, port)
            self.BO, self.delta_bo = q.transfert("BO", "coupe", de, self.coupure, -1, o)
            self.sys["BO"] = self.BO
            if q.B[vers]["type"] == "som":
                self.ecart = q.transfert("ERR", q.E, vers, ordre=o)[0]
            else:
                self.ecart = Systeme("ERR", p_add(self.BF.d, p_ech(self.BF.n, Fraction(-1))),
                                     self.BF.d)
        else:
            self.BO, self.delta_bo = self.BF, self.delta
            self.ecart = Systeme("ERR", p_add(self.BF.d, p_ech(self.BF.n, Fraction(-1))), self.BF.d)
            self.infos["BF"] = ("S/E", "Sortie S/E (sans boucle)", SYSTEMES["BF"][2])
        self.infos["BO"] = ("BO", "Boucle ouverte", SYSTEMES["BO"][2])
        # Le gain K du correcteur est-il en facteur dans la BO ?
        self.K, self.nom_K = 1.0, "k"
        if self.C is not None:
            q.facteur_C = 2
            L2 = q.transfert("BO", "coupe", de, self.coupure, -1, o)[0] if self.boucle else \
                q.transfert("BF", q.E, q.S, ordre=o)[0]
            q.facteur_C = 1
            if p_mul_libre(L2.n, self.BO.d) == p_ech(p_mul_libre(self.BO.n, L2.d), Fraction(2)):
                self.K, self.nom_K = float(lire_nb(p["K"], noms, "Gain K")), "K"
        self.sys_pert = {}
        if q.D is not None and q.D in amont:
            self.PERT = q.transfert("PERT", q.D, q.S, ordre=o)[0]
            self.sys["PERT"] = self.sys_pert["BF"] = self.PERT
        for k, i in zip(SONDES, q.sondes):
            self.sys[k] = q.transfert(k, q.E, i, ordre=o)[0]
            n = nom_bloc(q.B[i]).replace("$", "")
            self.infos[k] = (n, n, SYSTEMES[k][2])
            if q.D is not None and q.D in q.amont(i):
                self.sys_pert[k] = q.transfert(k, q.D, i, ordre=o)[0]
        self.sys = {k: self.sys[k] for k in SYSTEMES if k in self.sys}

    # ---- grille avec raffinement autour des résonances ------------------------
    def grille(self, a, b, n):
        w = [np.geomspace(a, b, n)]
        for x in np.concatenate([self.BO.poles, self.BO.zeros, self.poles_bf]):
            if x.imag > 0 and abs(x.real) < 0.3 * abs(x):
                u = np.geomspace(1e-5, 0.5, 60)
                w.append(x.imag * np.concatenate([1 - u, 1 + u]))
        w = np.unique(np.concatenate(w))
        return w[(w >= a) & (w <= b)]

    # ---- marges ----------------------------------------------------------------
    def _marges(self):
        L = self.BO
        w = self.grille(self.lo / 1e3, self.hi * 1e2, 6000)
        x = np.log(w)
        with np.errstate(all="ignore"):
            g = np.log(np.abs(L.H(w)))
        ph = L.phase(w)
        fg = lambda u: math.log(abs(complex(L.H(math.exp(u)))) or 1e-300)
        fp = lambda u, k: float(L.phase(np.array([math.exp(u)]))[0]) + 180 + 360 * k

        def passages(v, f):
            v = np.where(np.abs(v) < 1e-7, 0, v)
            idx = np.nonzero(np.isfinite(v) & (v != 0))[0]
            res = []
            s = np.sign(v[idx])
            for i in np.nonzero(s[1:] != s[:-1])[0]:
                a, b = x[idx[i]], x[idx[i + 1]]
                try:
                    res.append(math.exp(brentq(f, a, b, xtol=1e-13)))
                except (ValueError, OverflowError):
                    res.append(math.exp((a + b) / 2))
            return res

        wc = passages(g, fg)
        kmin = math.floor((-np.nanmax(ph) - 180) / 360)
        kmax = min(math.ceil((-np.nanmin(ph) - 180) / 360), kmin + 60)
        wp = []
        for k in range(kmin, kmax + 1):
            wp += passages(ph + 180 + 360 * k, lambda u, k=k: fp(u, k))
        m = {"wc": None, "Mp": math.inf, "wp": None, "Mg": math.inf, "retard": math.inf}
        for q in wc:
            f = (float(L.phase(np.array([q]))[0]) + 180) % 360
            r = math.radians(f) / q
            m["retard"] = min(m["retard"], r)
            f = f - 360 if f > 180 else f
            if m["wc"] is None or abs(f) < abs(m["Mp"]):
                m["wc"], m["Mp"] = q, f
        for q in wp:
            h = abs(complex(L.H(q)))
            if not (h > 0 and math.isfinite(h)):
                continue
            db = -20 * math.log10(h)
            if abs(db) > 290:       # simple artefact : pôle ou zéro sur l'axe
                continue
            if m["wp"] is None or abs(db) < abs(m["Mg"]):
                m["wp"], m["Mg"] = q, db
        with np.errstate(all="ignore"):
            e = np.abs(1 + L.H(w))
        i = int(np.nanargmin(e))
        m["module"], m["wmod"] = float(e[i]), float(w[i])
        return m

    def _freq_bf(self):
        F = self.BF
        k = F.gain_statique
        w = self.grille(self.lo / 10, self.hi * 10, 4000)
        a = np.abs(F.H(w))
        i = int(np.nanargmax(a))
        r = {"wr": None, "Mr": None, "bp": None}
        if self.stable_bf and k and math.isfinite(k):
            q = a / abs(k)
            if q[i] > 1.001:
                r["wr"], r["Mr"] = float(w[i]), 20 * math.log10(q[i])
            sous = np.nonzero(q < 1 / math.sqrt(2))[0]
            if len(sous) and sous[0] > 0:
                j = sous[0]
                f = lambda u: abs(complex(F.H(math.exp(u)))) / abs(k) - 1 / math.sqrt(2)
                r["bp"] = math.exp(brentq(f, math.log(w[j - 1]), math.log(w[j])))
        return r

    def _erreurs(self):
        """Limites exactes de ε(t) pour échelon, rampe et parabole unitaires."""
        if not self.stable_bf:
            return None
        n, d = self.ecart.n, self.ecart.d
        i = next((k for k, x in enumerate(n) if x), 99)
        r = []
        for k in range(3):
            r.append(0.0 if i > k else (float(n[i] / d[0]) if i == k else math.inf))
        return r

    # ---- temporel ----------------------------------------------------------------
    def _duree(self, k):
        s = self.sys[k]
        q = self.perf.get(k)
        if q and q["tr5"]:
            return max(2.5 * q["tr5"], 1.5 * (q["tr2"] or 0))
        h = s.horizon()
        return h if not s.stable else 0.6 * h

    def _tmax_auto(self):
        voir = [k for k in self.voir if not self.sys[k].impropre]
        boucle = [k for k in voir if k not in ("BO", "G")]
        if boucle and self.stable_bf:
            T = self._duree("BF")
        else:
            T = max([self._duree(k) for k in (boucle or voir)] or [self._duree("BF")])
        if self.p["signal"] in ("Sinus", "Carré"):
            T = max(min(T, 40 * math.pi / self.omega), 8 * math.pi / self.omega)
        if self.p["pert"] and self.pert_amp and boucle:
            T = self.pert_t + max(T, self.pert_t * 0.5)
        if self.p["mesures"]:
            T = max(T, max(self.p["mesures"]["t"]))
        return _joli(T)

    def temps(self, cles=None, n=3000):
        """(t, entrée, {clé: réponse ou None si impropre})"""
        t = np.linspace(0, self.tmax, n + 1)
        sig, A = self.p["signal"], self.amp
        imp, bloq = 0.0, False
        if sig == "Échelon":
            u = np.full_like(t, A)
        elif sig == "Impulsion":
            u, imp = np.zeros_like(t), A
        elif sig == "Rampe":
            u = A * t
        elif sig == "Sinus":
            u = A * np.sin(self.omega * t)
        else:
            u, bloq = A * np.where((self.omega * t / math.pi) % 2 < 1, 1.0, -1.0), True
        res = {}
        for k in (cles if cles is not None else self.voir):
            y = self.sys[k].simule(t, u, imp, bloq)
            if y is not None and self.p["pert"] and self.pert_amp:
                q = self._reponse_pert(k, t)
                y = y + q if q is not None else y
            res[k] = y
        return t, u, res

    def _reponse_pert(self, k, t):
        """Effet de l'échelon de perturbation (entrée du procédé)."""
        s = self.sys_pert.get(k)
        y = s.simule(t, np.full_like(t, self.pert_amp)) if s else None
        if y is None:
            return None
        r = np.interp(t - self.pert_t, t, y)
        r[t < self.pert_t] = 0
        return r

    # ---- lieu d'Evans ---------------------------------------------------------------
    def evans(self):
        Pn, Pd = pade(Fraction(str(self.BO.retard)), self.p["pade"])
        N, D = p_mul_libre(self.BO.n, Pn), p_mul_libre(self.BO.d, Pd)
        lgN, lgD = len(N), len(D)
        m = max(lgN, lgD)
        nn = np.array([float(x) for x in N] + [0.0] * (m - lgN))
        dd = np.array([float(x) for x in D] + [0.0] * (m - lgD))
        pol, zer = p_racines(D), p_racines(N)
        ech = [abs(x) for x in np.concatenate([pol, zer]) if x != 0] or [1.0]
        w0 = float(np.exp(np.mean(np.log(ech))))
        sc = w0 ** np.arange(m)
        nn, dd = nn * sc, dd * sc
        nb = max(lgN, lgD) - 1
        if nb == 0:
            return None

        def rac(k):
            r = np.roots((dd + k * nn)[::-1]) * w0
            return r if len(r) == nb else np.concatenate([r, np.full(nb - len(r), np.inf)])

        with np.errstate(all="ignore"):
            q = np.abs(np.polyval(dd[::-1], 1j) / np.polyval(nn[::-1], 1j))
        k0 = q if math.isfinite(q) and q > 0 else 1.0
        ks = np.unique(np.concatenate([[0.0, 1.0], np.geomspace(min(k0, 1) * 1e-4,
                                                                max(k0, 1) * 1e4, 500)]))
        R = [rac(k) for k in ks]
        cur = rac(1.0)
        fin = np.concatenate([pol, zer, cur[np.isfinite(cur)]])
        ext = max(np.ptp(fin.real), np.ptp(fin.imag), 0.5 * np.max(np.abs(fin)), 1e-9)
        big = 1e6 * ext

        def ordonne(a, b):
            a2 = np.where(np.isfinite(a), a, big)
            b2 = np.where(np.isfinite(b), b, big)
            C = np.minimum(np.abs(a2[:, None] - b2[None, :]), big)
            return b[linear_sum_assignment(C)[1]]

        ks = list(ks)
        i = 1
        R[0] = np.asarray(R[0], complex)
        while i < len(ks):
            R[i] = ordonne(R[i - 1], np.asarray(R[i], complex))
            a, b = R[i - 1], R[i]
            v = np.isfinite(a) & np.isfinite(b) & (np.abs(a) < 4 * ext) & (np.abs(b) < 4 * ext)
            if np.any(np.abs(a[v] - b[v]) > 0.007 * ext) and len(ks) < 3000 \
                    and ks[i] - ks[i - 1] > 1e-9 * ks[i]:
                km = 0.5 * (ks[i - 1] + ks[i])
                ks.insert(i, km)
                R.insert(i, rac(km))
                continue
            i += 1
        return {"k": np.array(ks), "R": np.array(R), "poles": pol, "zeros": zer,
                "cur": cur[np.isfinite(cur)], "ext": ext, "sens": 1 if (
                    N[-1] / D[-1]) > 0 else -1}

    # ---- textes --------------------------------------------------------------------
    def tex(self, s, nom=None, exp_retard=True):
        v = self.p["var"]
        t = tex_ft(s.n, s.d, v)
        if s.retard and exp_retard:
            t += r"\,e^{-%s\,%s}" % (tex_nb(s.retard), v)
        return ("%s = " % nom if nom else "") + t

    def compte_rendu(self):
        """Résultats sous forme de blocs (genre, contenu) indépendants de l'interface."""
        v, B = self.p["var"], []
        hz = self.p["hz"]
        puls = lambda w: "—" if w is None else (
            "%s Hz" % fmt(w / 2 / math.pi) if hz else "%s rad/s" % fmt(w))
        B.append(("h", "Stabilité"))
        ap = " (retard approché par Padé d'ordre %d)" % self.p["pade"] if self.T else ""
        bf = "Boucle fermée" if self.boucle else "Système (sans boucle)"
        if self.stable_bf:
            B.append(("ok", "%s STABLE%s" % (bf, ap)))
        else:
            r = self.routh_bf
            if r["changements"]:
                B.append(("bad", "%s INSTABLE : %d pôle(s) à partie réelle positive%s"
                          % (bf, r["changements"], ap)))
            else:
                B.append(("bad", "%s en limite de stabilité (pôle sur l'axe imaginaire)%s"
                          % (bf, ap)))
        r = self.routh_bo
        if not self.boucle:
            B.append(("p", "Le schéma ne contient aucune boucle. Les marges, Nyquist, Black-Nichols "
                      "et Evans décrivent ce que donnerait S/E rebouclé par un retour unitaire."))
        else:
            B.append(("p", "Boucle ouverte : %s." % (
                "stable" if self.stable_bo else "instable (%d pôle(s) à partie réelle positive)"
            % r["changements"] if r["changements"] else
            "non strictement stable (pôle(s) sur l'axe imaginaire)")))
        if self.modes_caches:
            B.append(("p", "Attention : %d pôle(s) simplifié(s) par un zéro dans S/E. Ces modes "
                      "restent pris en compte dans l'étude de stabilité." % self.modes_caches))
        m = self.marges
        B.append(("h", "Marges (boucle ouverte)"))
        deg = lambda x: "infinie" if math.isinf(x) else "%s °" % fmt(x)
        db = lambda x: "infinie" if math.isinf(x) else "%s dB" % fmt(x)
        B.append(("t", [["Indicateur", "Valeur", "Pulsation" if not hz else "Fréquence"],
                        ["Marge de phase", deg(m["Mp"]), puls(m["wc"])],
                        ["Marge de gain", db(m["Mg"]), puls(m["wp"])],
                        ["Marge de module", fmt(m["module"]), puls(m["wmod"])],
                        ["Marge de retard", "infinie" if math.isinf(m["retard"]) else
                         "%s s" % fmt(m["retard"]), "—"]]))
        if not self.stable_bf:
            B.append(("p", "La boucle fermée n'est pas stable : ces marges ne mesurent pas "
                      "une robustesse."))
        B.append(("h", "Performances temporelles (échelon unitaire)"))
        lig = [["Indicateur"] + [self.infos[k][0][:18] for k in self.perf]]
        s = lambda x, u="": "—" if x is None else fmt(x) + u
        for cle, nom, u in (("vf", "Valeur finale", ""), ("D", "Premier dépassement", " %"),
                            ("tp", "Temps de pic", " s"), ("tm", "Temps de montée 10-90 %", " s"),
                            ("tr5", "Temps de réponse à 5 %", " s"),
                            ("tr2", "Temps de réponse à 2 %", " s")):
            lig.append([nom] + [s(q[cle], u) if q else "—" for q in
                                self.perf.values()])
        B.append(("t", lig))
        B.append(("h", "Performances fréquentielles (boucle fermée)"))
        f = self.freq_bf
        B.append(("t", [["Indicateur", "Valeur"],
                        ["Bande passante à -3 dB", puls(f["bp"])],
                        ["Résonance", "aucune" if f["Mr"] is None else "%s dB" % fmt(f["Mr"])],
                        ["Résonance à", puls(f["wr"])]]))
        B.append(("h", "Précision : écart ε(t) en régime permanent"))
        B.append(("p", "Classe de la boucle ouverte : %d." % self.BO.classe))
        if self.erreurs:
            e = ["infini" if math.isinf(x) else fmt(x) for x in self.erreurs]
            B.append(("t", [["Entrée unitaire", "Écart ε(∞)"], ["Échelon 1", e[0]],
                            ["Rampe t", e[1]], ["Parabole t²/2", e[2]]]))
        else:
            B.append(("p", "Non défini : la boucle fermée n'est pas stable."))
        for nom, rac in (("Pôles de la boucle fermée", self.poles_bf),
                         ("Pôles de la boucle ouverte (sans le retard)", self.poles_bo),
                         ("Zéros de la boucle ouverte", self.BO.zeros)):
            B.append(("h", nom))
            if len(rac) == 0:
                B.append(("p", "Aucun."))
                continue
            lig = [["Valeur", "ω0 (rad/s)", "Amortissement ξ", "Constante de temps"]]
            for x in sorted(rac, key=lambda z: (abs(z), z.imag)):
                if x.imag < -1e-9 * abs(x):
                    continue
                reel = abs(x.imag) <= 1e-9 * abs(x)
                lig.append([fmt(x.real) if reel else "%s ± %sj" % (fmt(x.real), fmt(abs(x.imag))),
                            fmt(abs(x)), "—" if reel else fmt(-x.real / abs(x)),
                            "%s s" % fmt(-1 / x.real) if x.real < 0 else "—"])
            B.append(("t", lig))
        r = self.routh_bf
        B.append(("h", "Tableau de Routh (boucle fermée)"))
        if r["n"] > 12:
            B.append(("p", "Ordre trop élevé pour l'affichage."))
        else:
            lig = [["Puissance"] + ["Colonne %d" % (i + 1) for i in range(len(r["lignes"][0]))]]
            for i, L in enumerate(r["lignes"]):
                lig.append(["%s^%d" % (v, r["n"] - i)] + [
                    "ε" if j == 0 and i in r["eps"] else fmt(float(x)) for j, x in enumerate(L)])
            B.append(("t", lig))
        for n in r["notes"]:
            B.append(("p", n))
        B.append(("p", "Changements de signe dans la première colonne : %d." % r["changements"]))
        return B

    def resume(self):
        m = self.marges
        n = "BF" if self.boucle else "Système"
        t = [n + " stable" if self.stable_bf else n + " NON STABLE"]
        t.append("Mφ = " + ("∞" if math.isinf(m["Mp"]) else fmt(m["Mp"], 3) + "°"))
        t.append("Mg = " + ("∞" if math.isinf(m["Mg"]) else fmt(m["Mg"], 3) + " dB"))
        q = self.perf["BF"]
        if q:
            t.append("D = %s %%" % fmt(q["D"], 3))
            if q["tr5"] is not None:
                t.append("tr5% = " + fmt(q["tr5"], 3) + " s")
        if self.erreurs:
            t.append("ε échelon = " + fmt(self.erreurs[0], 3))
        return "   |   ".join(t)


def fmt(x, n=4):
    if x is None:
        return "—"
    if isinstance(x, float) and math.isinf(x):
        return "∞" if x > 0 else "-∞"
    if abs(x) < 1e-13:
        return "0"
    s = "%.*g" % (n, x)
    if "e" in s:
        a, b = s.split("e")
        s = "%se%d" % (a, int(b))
    return s


def tex_nb(x):
    s = fmt(float(x))
    if "e" in s:
        a, b = s.split("e")
        return r"10^{%s}" % b if a == "1" else r"%s{\cdot}10^{%s}" % (a, b)
    return s


def tex_poly(a, v):
    r = ""
    for i, c in enumerate(a):
        if c == 0:
            continue
        x = tex_nb(abs(float(c)))
        mon = "" if i == 0 else (v if i == 1 else "%s^{%d}" % (v, i))
        x = mon if (x == "1" and mon) else (x + (r"\," + mon if mon else ""))
        r += (" - " if c < 0 else " + " if r else "") + x
    return r.strip() or "0"


def tex_ft(n, d, v):
    """Écriture normalisée : terme de plus bas degré du dénominateur égal à 1."""
    k = next(x for x in d if x)
    n, d = [x / k for x in n], [x / k for x in d]
    if d == [UN]:
        return tex_poly(n, v)
    return r"\frac{%s}{%s}" % (tex_poly(n, v), tex_poly(d, v))


# ============================================================================
#  6. ASSISTANT DE RÉGLAGE
# ============================================================================

REGLAGES = {
    "Gain K pour une marge de phase": [("Mp", "Marge de phase (°)", "45")],
    "Gain K pour une marge de gain": [("Mg", "Marge de gain (dB)", "10")],
    "PI ou avance de phase (ωc et marge de phase)": [
        ("wc", "Pulsation de coupure ωc (rad/s)", "5"), ("Mp", "Marge de phase (°)", "50")],
    "Ziegler-Nichols (pompage) : P": [],
    "Ziegler-Nichols (pompage) : PI": [],
    "Ziegler-Nichols (pompage) : PID": [],
}


def regler(projet, methode, valeurs):
    """Renvoie (modifications du projet, message)."""
    v = {k: float(lire_nb(x, None, k)) for k, x in valeurs.items()}
    if projet["mode"] == "dessin" and Analyse(dict(projet), False).nom_K != "K":
        raise ErreurSaisie("L'assistant règle le bloc « Correcteur C(p) ». Placez ce bloc dans la "
                           "boucle ouverte au point marqué BO.")
    if methode.startswith("Gain K"):
        a = Analyse(dict(projet), False)
        L = a.BO
        w = a.grille(a.lo / 1e3, a.hi * 1e2, 6000)
        cible = -180 + v.get("Mp", 0.0)
        ph = L.phase(w)
        pas = []
        for k in range(-3, 4):
            f = ph - cible - 360 * k
            for i in np.nonzero(f[1:] * f[:-1] < 0)[0]:
                if abs(f[i] - f[i + 1]) < 90:
                    pas.append(brentq(lambda x: float(L.phase(np.array([x]))[0]) - cible - 360 * k,
                                      w[i], w[i + 1]))
        ratios = []
        for x in sorted(pas):
            g = abs(complex(L.H(x)))
            ratios.append(1 / g if "phase" in methode else 10 ** (-v["Mg"] / 20) / g)
        for r in ratios:
            K = a.K * r
            q = dict(projet, K="%.6g" % K)
            b = Analyse(q, False)
            ok = b.stable_bf and (abs(b.marges["Mp"] - v["Mp"]) < 0.5 if "phase" in methode
                                  else abs(b.marges["Mg"] - v["Mg"]) < 0.1)
            if ok:
                return {"K": q["K"]}, "K = %s\n\n%s" % (q["K"], b.resume())
        raise ErreurSaisie("Aucun gain de même signe que K ne donne cette marge avec une "
                           "boucle fermée stable.")
    if methode.startswith("PI"):
        if v["wc"] <= 0:
            raise ErreurSaisie("ωc doit être strictement positive.")
        a = Analyse(dict(projet, type="Proportionnel", corr={}, K="1"), False)
        wc = v["wc"]
        g = abs(complex(a.BO.H(wc)))
        besoin = v["Mp"] - 180 - float(a.BO.phase(np.array([wc]))[0])
        besoin = (besoin + 180) % 360 - 180
        if -89 < besoin <= 0:
            Ti = math.tan(math.radians(90 + min(besoin, -1))) / wc
            K = 1 / (g * math.hypot(1, 1 / (wc * Ti)))
            ch = {"type": "PI", "corr": {"Ti": "%.5g" % Ti}, "K": "%.5g" % K}
        elif 0 < besoin <= 70:
            s = math.sin(math.radians(max(besoin, 1)))
            al = (1 + s) / (1 - s)
            ch = {"type": "Avance de phase", "K": "%.5g" % (1 / (g * math.sqrt(al))),
                  "corr": {"a": "%.5g" % al, "T": "%.5g" % (1 / (wc * math.sqrt(al)))}}
        else:
            raise ErreurSaisie("Déphasage à apporter : %s°. Hors de portée d'un PI (-89° à 0°) "
                               "ou d'une seule avance de phase (0° à 70°)." % fmt(besoin, 3))
        b = Analyse(dict(projet, **ch), False)
        d = ", ".join("%s = %s" % x for x in ch["corr"].items())
        return ch, "Correcteur retenu : %s\nK = %s, %s\n\n%s" % (ch["type"], ch["K"], d, b.resume())
    a = Analyse(dict(projet, type="Proportionnel", corr={}, K="1"), False)
    m = a.marges
    Ku = 10 ** (m["Mg"] / 20) if math.isfinite(m["Mg"]) else None
    if Ku:
        limite = Analyse(dict(projet, type="Proportionnel", corr={}, K="%.10g" % (Ku * 0.98)), False)
    if not Ku or not limite.stable_bf:
        raise ErreurSaisie("Pas de gain critique : la méthode de Ziegler-Nichols par pompage "
                           "ne s'applique pas à ce procédé.")
    Tu = 2 * math.pi / m["wp"]
    t = methode.rsplit(" ", 1)[1]
    k, corr, typ = {"P": (0.5, {}, "Proportionnel"), "PI": (0.45, {"Ti": Tu / 1.2}, "PI"),
                    "PID": (0.6, {"Ti": Tu / 2, "Td": Tu / 8, "N": 10}, "PID")}[t]
    ch = {"type": typ, "K": "%.5g" % (k * Ku), "corr": {c: "%.5g" % x for c, x in corr.items()}}
    b = Analyse(dict(projet, **ch), False)
    d = "".join(", %s = %s" % x for x in ch["corr"].items())
    return ch, "Gain critique Ku = %s, période Tu = %s s\nK = %s%s\n\n%s" % (
        fmt(Ku), fmt(Tu), ch["K"], d, b.resume())


# ============================================================================
#  7. TRACÉS
# ============================================================================

logging.getLogger("matplotlib").setLevel(logging.ERROR)
matplotlib.rcParams.update({
    "font.size": 9, "figure.dpi": 100, "axes.edgecolor": "#aaaaaa", "axes.labelcolor": ENCRE,
    "text.color": ENCRE, "xtick.color": ENCRE2, "ytick.color": ENCRE2,
    "axes.titlesize": 10.5, "axes.titleweight": "bold", "axes.grid": False,
    "legend.frameon": True, "legend.framealpha": 0.9, "legend.edgecolor": "#dddddd",
    "legend.fontsize": 8, "lines.linewidth": 2.0,
    "axes.spines.top": False, "axes.spines.right": False,
})


def _axe(ax, titre, x, y):
    ax.set_title(titre, loc="left")
    ax.set_xlabel(x)
    ax.set_ylabel(y)
    ax.grid(True, which="major", color=GRILLE, lw=0.7)
    ax.set_axisbelow(True)


def _info(ligne, genre, nom, extra=None):
    """Attache à une courbe les données lues par le curseur de mesure."""
    ligne.infos = (genre, nom, extra)
    return ligne


def _legende(ax, **kw):
    h, _ = ax.get_legend_handles_labels()
    if len(h) >= 2:
        ax.legend(**kw)


def _vide(ax, texte):
    ax.set_axis_off()
    ax.text(0.5, 0.5, texte, ha="center", va="center", color=ENCRE2, transform=ax.transAxes)


def _lim(ax, ys, bornes=None):
    v = np.concatenate([y[np.isfinite(y)] for y in ys]) if ys else np.array([])
    if len(v) == 0:
        return
    a, b = float(v.min()), float(v.max())
    e = (b - a) or abs(b) or 1.0
    ax.set_ylim(a - 0.06 * e, b + 0.10 * e)


def courbes_temps(an):
    """Courbes que l'on peut afficher ou masquer dans l'onglet Temporel : (clé, nom, couleur)."""
    r = [] if an.p["signal"] == "Impulsion" else [("entree", "Entrée e(t)", "#999999")]
    r += [(k, an.infos[k][1], an.infos[k][2]) for k in an.voir]
    r += [("ref%d" % i, q[0], q[2]) for i, q in enumerate(an.refs)]
    return r + ([("mesures", "Mesures", "#555555")] if an.p["mesures"] else [])


def trace_temps(ax, an, axc=None):
    """Réponses temporelles ; la commande u(t) a son propre graphique (axc)."""
    t, u, res = an.temps()
    sig = an.p["signal"]
    noms = {"Échelon": "à un échelon", "Impulsion": "impulsionnelle", "Rampe": "à une rampe",
            "Sinus": "à un sinus", "Carré": "à un signal carré"}
    _axe(ax, "Réponse " + noms[sig], "Temps (s)", "Amplitude")
    ys, impropres = [], []
    caches = an.p["caches"]
    cles = [k for k in an.visibles if not (k == "CMD" and axc is not None)]
    if sig != "Impulsion" and "entree" not in caches:
        ax.plot(t, u, color="#999999", lw=1.2, ls="--", label="Entrée e(t)")
        ys.append(u)
    for k in cles:
        nom, desc, c = an.infos[k]
        if res[k] is None:
            impropres.append(nom)
            continue
        _info(ax.plot(t, res[k], color=c, label=desc, zorder=4)[0], "temps", nom)
        ys.append(res[k])
    # Une BO (ou G) qui diverge ne doit pas écraser les courbes de la boucle fermée
    divergents = [k for k in cles if k in ("BO", "G") and res[k] is not None
                  and not an.sys[k].stable]
    if divergents and an.stable_bf and any(
            k not in ("BO", "G") and res[k] is not None for k in cles):
        ys = [y for y in ys if not any(y is res[k] for k in divergents)]
        ax.text(0.99, 0.01, "Échelle réglée sur la boucle fermée (%s diverge)" % ", ".join(
            divergents), transform=ax.transAxes, ha="right", fontsize=7.5, color=ENCRE2)
    # Les réglages mémorisés suivent le premier système affiché
    ref = next((k for k in cles + an.voir if res[k] is not None), None)
    for i, (nom, a, c, st) in enumerate(an.refs):
        if ref and "ref%d" % i not in caches:
            a.tmax = an.tmax
            y = a.temps([ref])[2][ref] if ref in a.sys else None
            if y is not None:
                _info(ax.plot(t, y, color=c, ls=st, lw=1.6, zorder=3, label="%s (%s)" % (
                    nom, an.infos[ref][0]))[0], "temps", nom)
                ys.append(y)
    m = an.p["mesures"]
    if m and "mesures" not in caches:
        ax.plot(m["t"], m["y"], ls="none", marker="o", ms=3.5, color="#555555", mfc="white",
                label="Mesures importées", zorder=5)
        ys.append(np.array(m["y"], float))
    # Repères : bande à 5 %, dépassement
    q = an.perf.get(ref) if ref in cles else None
    if an.p["reperes"] and sig == "Échelon" and q and an.amp and not (
            an.p["pert"] and ref in an.sys_pert):
        vf = q["vf"] * an.amp
        ax.axhspan(vf * 0.95, vf * 1.05, color=an.infos[ref][2], alpha=0.10, lw=0)
        if q["tr5"] and q["tr5"] < an.tmax:
            ax.axvline(q["tr5"], color=ENCRE2, lw=1, ls=":")
            ax.annotate("tr5%% = %s s" % fmt(q["tr5"], 3), (q["tr5"], 0.03),
                        xycoords=("data", "axes fraction"), xytext=(4, 0),
                        textcoords="offset points", fontsize=8, color=ENCRE2)
        if q["tp"] and q["D"] > 1 and q["tp"] < an.tmax:
            ax.plot([q["tp"]], [q["ymax"] * an.amp], "o", ms=6, color=an.infos[ref][2],
                    mec="white", zorder=6)
            ax.annotate("D = %s %%" % fmt(q["D"], 3), (q["tp"], q["ymax"] * an.amp),
                        xytext=(6, 5), textcoords="offset points", fontsize=8)
    if an.p["pert"] and an.pert_amp and any(k in an.visibles for k in an.sys_pert) \
            and an.pert_t < an.tmax:
        ax.axvline(an.pert_t, color=ENCRE2, lw=1, ls="-.")
        ax.annotate("perturbation", (an.pert_t, 0.97), xycoords=("data", "axes fraction"),
                    xytext=(4, 0), textcoords="offset points", fontsize=8, color=ENCRE2, va="top")
    if impropres:
        ax.text(0.5, 0.5, "Non simulable (système impropre) : " + ", ".join(impropres) +
                "\nAjoutez un filtre sur l'action dérivée.", ha="center", transform=ax.transAxes,
                color=ENCRE2)
    if not ys and not impropres:
        ax.text(0.5, 0.5, "Aucune courbe affichée : cochez-en une.", ha="center",
                transform=ax.transAxes, color=ENCRE2)
    _lim(ax, ys)
    ax.set_xlim(0, an.tmax)
    _legende(ax, loc="best")
    if axc is not None:
        _axe(axc, "Commande u(t)", "Temps (s)", "Amplitude")
        if res["CMD"] is None:
            axc.text(0.5, 0.5, "Commande non simulable : correcteur impropre (filtre N = 0).",
                     ha="center", transform=axc.transAxes, color=ENCRE2)
        else:
            _info(axc.plot(t, res["CMD"], color=SYSTEMES["CMD"][2])[0], "temps", "Commande")
            _lim(axc, [res["CMD"]])
        axc.set_xlim(0, an.tmax)


def _asymptotes(s, w):
    k, m = s.bas
    g = 20 * np.log10(abs(k)) + 20 * m * np.log10(w)
    ph = np.full(w.shape, 90.0 * m + (-180 if k < 0 else 0))
    for rac, sg in ((s.zeros, 1), (s.poles, -1)):
        for r in rac:
            if r == 0:
                continue
            x = np.maximum(0, np.log10(w / abs(r)))
            g = g + sg * 20 * x
            cote = 1 if r.real < 1e-8 * abs(r) else -1
            ph = ph + np.where(w > abs(r), sg * cote * 90.0, 0)
    return g, ph


def trace_bode(ax1, ax2, an):
    w = an.w
    hz = an.p["hz"]
    f = w / (2 * math.pi) if hz else w
    _axe(ax1, "Diagramme de Bode", "", "Gain (dB)")
    _axe(ax2, "", "Fréquence (Hz)" if hz else "Pulsation ω (rad/s)", "Phase (°)")
    for ax in (ax1, ax2):
        ax.set_xscale("log")
        ax.grid(True, which="minor", axis="x", color="#eeeeee", lw=0.5)
    gs, phs = [], []

    def courbe(s, nom, desc, c, st="-", lw=2.0):
        with np.errstate(all="ignore"):
            g = 20 * np.log10(np.abs(s.H(w)))
        ph = s.phase(w)
        _info(ax1.plot(f, g, color=c, ls=st, lw=lw, label=desc)[0], "gain", nom)
        _info(ax2.plot(f, ph, color=c, ls=st, lw=lw, label=desc)[0], "phase", nom)
        gs.append(np.clip(g, -300, 300))
        phs.append(ph)

    for k in an.voir:
        nom, desc, c = an.infos[k]
        courbe(an.sys[k], nom, desc, c)
        if an.p["asymptotes"] and an.sys[k]._freq is None:
            g, ph = _asymptotes(an.sys[k], w)
            ax1.plot(f, g, color=c, lw=1, ls="--", alpha=0.75)
            ax2.plot(f, ph, color=c, lw=1, ls="--", alpha=0.75)
            phs.append(ph)
    if an.voir:
        for nom, a, c, st in [r for r in an.refs if an.voir[0] in r[1].sys]:
            courbe(a.sys[an.voir[0]], nom, "%s (%s)" % (nom, an.infos[an.voir[0]][0]), c, st, 1.6)
    if gs:
        g = np.concatenate(gs)
        g = g[np.isfinite(g)]
        a, b = float(g.min()), float(g.max())
        a = max(a, b - 200)
        ax1.set_ylim(a - 5, b + 8)
        q = np.concatenate(phs)
        a, b = max(float(np.nanmin(q)), float(np.nanmax(q)) - 900), float(np.nanmax(q))
        e = max(b - a, 60)
        ax2.set_ylim(a - 0.08 * e, b + 0.08 * e)
        pas = next(x for x in (15, 30, 45, 90, 180, 360) if e * 1.16 / x <= 8)
        ax2.yaxis.set_major_locator(matplotlib.ticker.MultipleLocator(pas))
    m = an.marges
    u = 2 * math.pi if hz else 1
    if "BO" in an.voir and an.p["reperes"]:
        ax1.axhline(0, color=ENCRE2, lw=1)
        if m["wc"] and an.wmin < m["wc"] < an.wmax:
            ph = float(an.BO.phase(np.array([m["wc"]]))[0])
            for ax in (ax1, ax2):
                ax.axvline(m["wc"] / u, color=ENCRE2, lw=1, ls=":")
            ax2.plot([m["wc"] / u] * 2, [ph, ph - m["Mp"]], color=ENCRE, lw=2.5,
                     solid_capstyle="butt")
            ax2.annotate("Mφ = %s°" % fmt(m["Mp"], 3), (m["wc"] / u, ph - m["Mp"] / 2),
                         xytext=(6, 0), textcoords="offset points", va="center", fontsize=8,
                         bbox=dict(fc="white", ec="none", alpha=0.8, pad=1))
            ax2.axhline(ph - m["Mp"], color=ENCRE2, lw=1)
        if m["wp"] and an.wmin < m["wp"] < an.wmax:
            for ax in (ax1, ax2):
                ax.axvline(m["wp"] / u, color=ENCRE2, lw=1, ls=":")
            ax1.plot([m["wp"] / u] * 2, [0, -m["Mg"]], color=ENCRE, lw=2.5,
                     solid_capstyle="butt")
            ax1.annotate("Mg = %s dB" % fmt(m["Mg"], 3), (m["wp"] / u, -m["Mg"] / 2),
                         xytext=(6, 0), textcoords="offset points", va="center", fontsize=8,
                         bbox=dict(fc="white", ec="none", alpha=0.8, pad=1))
    ax1.set_xlim(f[0], f[-1])
    ax2.set_xlim(f[0], f[-1])
    _legende(ax1, loc="best")
    if not an.voir:
        ax1.text(0.5, 0.5, "Aucun système sélectionné.", transform=ax1.transAxes, ha="center")


def trace_nyquist(ax, an):
    _axe(ax, "Lieu de Nyquist (boucle ouverte)", "Partie réelle", "Partie imaginaire")
    w = an.grille(an.lo / 100, an.hi * 10, 6000)
    L = an.BO.H(w)
    L = np.where(np.abs(L) < 1e6, L, np.nan)
    th = np.linspace(0, 2 * math.pi, 200)
    ax.plot(np.cos(th), np.sin(th), color="#999999", lw=1, ls=":", label="Cercle unité")
    c = SYSTEMES["BO"][2]
    _info(ax.plot(L.real, L.imag, color=c, label="BO, ω > 0", zorder=4)[0], "complexe", "BO", w)
    ax.plot(L.real, -L.imag, color=c, lw=1.2, ls="--", label="BO, ω < 0", zorder=3)
    for nom, a, cc, st in an.refs:
        h = a.BO.H(w)
        h = np.where(np.abs(h) < 1e6, h, np.nan)
        _info(ax.plot(h.real, h.imag, color=cc, ls=st, lw=1.6, label=nom)[0], "complexe", nom, w)
    mod = an.marges["module"]
    if an.p["reperes"] and an.stable_bf and 0.02 < mod:
        ax.add_patch(Circle((-1, 0), mod, fill=False, ec=ENCRE2, lw=1))
        ax.annotate("marge de module %s" % fmt(mod, 3), (-1, -mod), xytext=(0, -11),
                    textcoords="offset points", ha="center", fontsize=8, color=ENCRE2, zorder=7,
                    bbox=dict(fc="white", ec="none", alpha=0.8, pad=1))
    ax.plot([-1], [0], "+", ms=12, mew=2.2, color="#c0262d", zorder=6)
    ax.annotate("-1", (-1, 0), xytext=(-6, 7), textcoords="offset points", ha="right",
                color=ENCRE, fontweight="bold")
    ax.axhline(0, color="#aaaaaa", lw=0.8)
    ax.axvline(0, color="#aaaaaa", lw=0.8)
    v = L[np.isfinite(L)]
    r = float(np.max(np.abs(v))) if len(v) else 1
    if r > 12:
        v = v[np.abs(v) <= 4]
        ax.text(0.99, 0.01, "Vue centrée sur le point -1 (zoom arrière pour tout voir)",
                transform=ax.transAxes, ha="right", fontsize=7.5, color=ENCRE2)
    x0 = min(-1.6, float(v.real.min()) if len(v) else 0)
    x1 = max(1.2, float(v.real.max()) if len(v) else 0)
    y1 = max(1.3, float(np.abs(v.imag).max()) if len(v) else 0)
    e = 0.06 * (x1 - x0)
    # Flèche du sens des ω croissants, dans la zone visible
    vis = np.nonzero(np.isfinite(L) & (np.abs(L) < min(r, 4) * 0.75) & (
        np.abs(L) > min(r, 4) * 0.15))[0]
    if len(vis) > 2:
        i = min(max(vis[len(vis) // 3], 1), len(L) - 2)
        j = i + 1
        while j < len(L) - 1 and abs(L[j] - L[i]) < 0.02 * y1:
            j += 1
        if np.isfinite(L[j]) and L[j] != L[i]:
            ax.annotate("", (L[j].real, L[j].imag), (L[i].real, L[i].imag), zorder=5,
                        arrowprops=dict(arrowstyle="-|>", color=c, lw=2, mutation_scale=16))
    ax.set_aspect("equal", adjustable="datalim")
    ax.set_xlim(x0 - e, x1 + e)
    ax.set_ylim(-y1 * 1.08, y1 * 1.08)
    _legende(ax, loc="upper right")


def trace_black(ax, an):
    _axe(ax, "Black-Nichols (boucle ouverte)", "Phase (°)", "Gain (dB)")
    w = an.grille(min(an.wmin, an.lo), max(an.wmax, an.hi), 3000)
    series = [("BO", an.BO, SYSTEMES["BO"][2], "-", "BO")] + [
        (nom, a.BO, c, st, nom) for nom, a, c, st in an.refs]
    vues = []
    for nom, s, c, st, lab in series:
        with np.errstate(all="ignore"):
            g = 20 * np.log10(np.abs(s.H(w)))
        ph = s.phase(w)
        _info(ax.plot(ph, g, color=c, ls=st, label=lab, zorder=4)[0], "black", nom, w)
        ok = np.isfinite(g) & (g > -45) & (g < 45)
        if np.any(ok):
            vues.append((ph[ok].min(), ph[ok].max(), g[ok].min(), g[ok].max()))
    if vues:
        v = np.array(vues)
        x0, x1 = max(v[:, 0].min(), v[:, 1].max() - 400), v[:, 1].max()
        y0, y1 = v[:, 2].min(), v[:, 3].max()
    else:
        x0, x1, y0, y1 = -270, 0, -40, 40
    x0, x1 = min(x0, -225) - 5, max(x1, -60) + 5
    y0, y1 = min(y0, -20) - 2, max(y1, 20) + 2
    # Abaque : contours de gain et de phase de la boucle fermée (retour unitaire)
    th = np.radians(np.linspace(0.5, 359.5, 720))
    for n in range(math.floor(x0 / 360), math.ceil(x1 / 360) + 1):
        for db in (12, 6, 2.3, 0, -3, -6, -12, -20):
            F = 10 ** (db / 20) * np.exp(-1j * th)
            z = F / (1 - F)
            ph = np.degrees(np.angle(z)) % 360 - 360 + 360 * n + 360
            g = 20 * np.log10(np.abs(z))
            o = np.argsort(ph) if db < 0 else np.arange(len(ph))
            ph, g = ph[o], g[o]
            fort = db == 2.3
            ax.plot(ph, g, color="#8a5a00" if fort else "#b9b9b9", lw=1.3 if fort else 0.7, zorder=1)
            vis = np.nonzero((ph > x0) & (ph < x1) & (g > y0 + 2) & (g < y1 - 2))[0]
            if len(vis):
                i = vis[np.argmax(g[vis])] if db >= 0 else vis[-1]
                ax.text(ph[i], g[i], "%s dB" % fmt(db), fontsize=7, color=ENCRE2, zorder=2,
                        ha="right" if db < 0 else "center", va="bottom", clip_on=True)
        r = np.logspace(-3, 3, 500)
        for deg in (-5, -20, -45, -90, -135, -180, -225, -270, -315, -340, -355):
            F = r * np.exp(1j * math.radians(deg))
            with np.errstate(all="ignore"):
                z = F / (1 - F)
                ph = np.degrees(np.angle(z)) % 360 - 360 + 360 * n + 360
                g = 20 * np.log10(np.abs(z))
            ph[np.nonzero(np.abs(np.diff(ph)) > 90)[0]] = np.nan
            ax.plot(ph, g, color="#dddddd", lw=0.6, zorder=0)
        q = -180 + 360 * n
        if x0 < q < x1:
            ax.plot([q], [0], "+", ms=12, mew=2.2, color="#c0262d", zorder=6)
    m = an.marges
    if an.p["reperes"]:
        if m["wc"]:
            a = float(an.BO.phase(np.array([m["wc"]]))[0])
            ax.plot([a - m["Mp"], a], [0, 0], color=ENCRE, lw=2.5, zorder=5)
            ax.annotate("Mφ", (a - m["Mp"] / 2, 0), xytext=(0, 5), ha="center",
                        textcoords="offset points", fontsize=8, zorder=6)
        if m["wp"]:
            a = float(an.BO.phase(np.array([m["wp"]]))[0])
            ax.plot([a, a], [0, -m["Mg"]], color=ENCRE, lw=2.5, zorder=5)
            ax.annotate("Mg", (a, -m["Mg"] / 2), xytext=(-5, 0), ha="right",
                        textcoords="offset points", fontsize=8, zorder=6)
    ax.set_xlim(x0, x1)
    ax.set_ylim(y0, y1)
    ax.xaxis.set_major_locator(matplotlib.ticker.MultipleLocator(45 if x1 - x0 < 450 else 90))
    _legende(ax, loc="lower right")


def trace_evans(ax, an):
    _axe(ax, "Lieu d'Evans (pôles de la BF quand le gain varie)", "Partie réelle",
         "Partie imaginaire")
    E = an.evans()
    if E is None:
        return _vide(ax, "Système sans dynamique : pas de lieu d'Evans.")
    lab = "Lieu des pôles"
    for j in range(E["R"].shape[1]):
        z = np.where(np.isfinite(E["R"][:, j]) & (np.abs(E["R"][:, j]) < 1e3 * E["ext"]),
                     E["R"][:, j], np.nan)
        _info(ax.plot(z.real, z.imag, color=SYSTEMES["BO"][2], lw=1.8, label=lab)[0],
              "evans", an.nom_K, E["k"] * an.K)
        lab = None
    ax.plot(E["poles"].real, E["poles"].imag, "x", ms=9, mew=2, color=ENCRE, ls="none",
            label="Pôles BO", zorder=5)
    if len(E["zeros"]):
        ax.plot(E["zeros"].real, E["zeros"].imag, "o", ms=8, mew=1.8, mfc="none", color=ENCRE,
                ls="none", label="Zéros BO", zorder=5)
    ax.plot(E["cur"].real, E["cur"].imag, "s", ms=7, color=SYSTEMES["BF"][2], mec="white",
            ls="none", label="Pôles BF (%s = %s)" % (an.nom_K, fmt(an.K)), zorder=6)
    z = np.concatenate([E["poles"], E["zeros"], E["cur"]])
    x0, x1 = min(z.real.min(), 0), max(z.real.max(), 0)
    e = E["ext"] * 0.25
    x0, x1, y1 = x0 - e, x1 + e, max(np.abs(z.imag).max() + e, 0.45 * (x1 - x0 + 2 * e))
    n = len(E["poles"]) - len(E["zeros"])
    if n > 1:
        s0 = float((E["poles"].sum() - E["zeros"].sum()).real) / n
        for q in range(n):
            a = math.pi * ((2 * q + 1) if E["sens"] > 0 else 2 * q) / n
            if abs(math.sin(a)) > 1e-6:
                r = 6 * E["ext"]
                ax.plot([s0, s0 + r * math.cos(a)], [0, r * math.sin(a)], color="#999999",
                        lw=0.9, ls="--", zorder=1)
    if an.p["reperes"]:
        for xi in (0.2, 0.4, 0.7):
            a = math.acos(xi)
            r = 20 * max(abs(x0), y1)
            for sg in (1, -1):
                ax.plot([0, -r * math.cos(a)], [0, sg * r * math.sin(a)], color="#cccccc", lw=0.8,
                        zorder=0)
            q = min(0.93 * y1 / math.sin(a), 0.93 * abs(x0) / math.cos(a))
            ax.text(-q * math.cos(a), q * math.sin(a), "ξ=%s" % fmt(xi), fontsize=7,
                    color=ENCRE2, clip_on=True)
    ax.axhline(0, color="#aaaaaa", lw=0.8)
    ax.axvline(0, color="#aaaaaa", lw=1.2)
    ax.set_aspect("equal", adjustable="datalim")
    ax.set_xlim(x0, x1)
    ax.set_ylim(-y1, y1)
    _legende(ax, loc="best")


def trace_poles(ax, an):
    _axe(ax, "Pôles et zéros de la boucle fermée S/E", "Partie réelle", "Partie imaginaire")
    P, Z = an.poles_bf, an.BF.zeros
    if len(P) == 0 and len(Z) == 0:
        return _vide(ax, "Aucun pôle ni zéro.")
    inst = P.real >= -1e-7 * np.maximum(np.abs(P), 1e-30)
    for masque, c, nom in ((~inst, SYSTEMES["BF"][2], "Pôles stables"),
                           (inst, "#c0262d", "Pôles non stables")):
        if np.any(masque):
            ax.plot(P[masque].real, P[masque].imag, "x", ms=10, mew=2.4, color=c, ls="none",
                    label=nom, zorder=4)
    if len(Z):
        ax.plot(Z.real, Z.imag, "o", ms=8, mew=1.8, mfc="none", color=ENCRE, ls="none",
                label="Zéros", zorder=3)
    z = np.concatenate([P, Z])
    e = max(np.ptp(np.append(z.real, 0)), np.ptp(z.imag), 1e-9)
    x0, x1 = min(z.real.min(), 0) - 0.15 * e, max(z.real.max(), 0) + 0.2 * e
    y1 = max(np.abs(z.imag).max() + 0.15 * e, 0.4 * (x1 - x0))
    ax.set_xlim(x0, x1)
    ax.set_ylim(-y1, y1)
    ax.axvspan(0, x1 + 100 * e, color="#c0262d", alpha=0.06, lw=0)
    ax.axhline(0, color="#aaaaaa", lw=0.8)
    ax.axvline(0, color="#aaaaaa", lw=1.2)
    ax.text(0.99, 0.02, "zone instable", ha="right", transform=ax.transAxes, fontsize=8,
            color=ENCRE2)
    _legende(ax, loc="best")


def _tex_ajuste(fig, x, y, s, taille, largeur, **kw):
    """Écrit une formule en réduisant la police pour tenir dans la largeur (fraction)."""
    from matplotlib.backends.backend_agg import FigureCanvasAgg
    t = fig.text(x, y, s, fontsize=taille, **kw)
    rend = FigureCanvasAgg(fig).get_renderer() if not hasattr(
        fig.canvas, "get_renderer") else fig.canvas.get_renderer()
    l = t.get_window_extent(rend).width / fig.bbox.width
    if l > largeur:
        t.set_fontsize(max(4.0, taille * largeur / l))
    return t


def trace_schema(fig, an, bas=0.0, haut=1.0):
    """Schéma-bloc et fonctions de transfert, entre deux ordonnées de la figure."""
    v = an.p["var"]
    H = haut - bas
    if an.p["mode"] == "dessin":
        trace_dessin(fig.add_axes([0.03, bas + 0.30 * H, 0.94, 0.68 * H]), an)
        F = [("FTBO", an.BO)] if an.boucle else []
        F += [("FTBF" if an.boucle else "S/E", an.BF)]
        if an.C is not None:
            F.insert(0, ("C", an.C))
        for i, (n, s) in enumerate(F):
            n = "%s(%s)" % (n, v)
            if s._freq is None:
                _tex_ajuste(fig, 0.05, bas + (0.26 - 0.095 * i) * H, "$%s$" % an.tex(s, n), 12, 0.9,
                            va="center")
            else:
                fig.text(0.05, bas + (0.26 - 0.095 * i) * H, "%s : retard dans la boucle, pas de "
                         "fraction rationnelle exacte (calcul numérique)." % n, fontsize=9,
                         color=ENCRE2, va="center")
        return
    ax = fig.add_axes([0.03, bas + 0.50 * H, 0.94, 0.48 * H])
    ax.set_xlim(0, 100)
    ax.set_ylim(0, 40)
    ax.set_axis_off()

    def fl(*pts, tete=True):
        for a, b in zip(pts[:-2], pts[1:-1]):
            ax.plot([a[0], b[0]], [a[1], b[1]], color=ENCRE, lw=1.4, solid_capstyle="round")
        if tete:
            ax.add_patch(FancyArrowPatch(pts[-2], pts[-1], arrowstyle="-|>", mutation_scale=11,
                                         color=ENCRE, lw=1.4, shrinkA=0, shrinkB=0))
        else:
            a, b = pts[-2:]
            ax.plot([a[0], b[0]], [a[1], b[1]], color=ENCRE, lw=1.4)

    def bloc(x, y, nom, sous, c):
        ax.add_patch(Rectangle((x - 8, y - 5), 16, 10, fc="white", ec=c, lw=2))
        ax.text(x, y, nom, ha="center", va="center", fontsize=13, style="italic")
        ax.text(x, y - 7.6, sous, ha="center", va="center", fontsize=8, color=ENCRE2)

    def som(x, y):
        ax.plot([x], [y], "o", ms=17, mfc="white", mec=ENCRE, mew=1.4)

    y0, y1 = 28, 8
    fl((3, y0), (16.2, y0))
    som(18, y0)
    fl((19.8, y0), (30, y0))
    bloc(38, y0, "C(%s)" % v, an.p["type"], SYSTEMES["CMD"][2])
    fl((46, y0), (54.2, y0))
    som(56, y0)
    fl((56, 39), (56, y0 + 3.3))
    fl((57.8, y0), (64, y0))
    bloc(72, y0, "G(%s)" % v, "Procédé" + (" + retard %s s" % fmt(an.T) if an.T else ""),
         SYSTEMES["G"][2])
    fl((80, y0), (97, y0))
    fl((88, y0), (88, y1), (59, y1))
    ax.plot([88], [y0], "o", ms=5, color=ENCRE)
    bloc(51, y1, "H(%s)" % v, "Retour", "#6a4ce2")
    fl((43, y1), (18, y1), (18, y0 - 3.3))
    for x, y, s in ((5, y0 + 2.5, "E"), (24, y0 + 2.5, "ε"), (50, y0 + 2.5, "U"),
                    (94, y0 + 2.5, "S"), (58, 37, "D"), (14.6, y0 + 3.2, "+"),
                    (15.2, y0 - 4.5, "−"), (52.8, y0 + 3.6, "+"), (59, y0 + 4.6, "+")):
        ax.text(x, y, s, fontsize=11, ha="center", va="center")
    F = [("C(%s)" % v, an.C), ("G(%s)" % v, an.G), ("H(%s)" % v, an.Hr),
         (r"FTBO(%s)" % v, an.BO)]
    if an.T:
        cote = [(n, "$%s$" % an.tex(s, n)) for n, s in F]
        cote.append(("BF", r"$FTBF(%s) = \frac{C(%s)\,G(%s)}{1 + FTBO(%s)}$" % (v, v, v, v)))
    else:
        cote = [(n, "$%s$" % an.tex(s, n)) for n, s in F + [("FTBF(%s)" % v, an.BF)]]
    ps = [0.41, 0.41, 0.41, 0.255, 0.09]
    xs = [0.05, 0.36, 0.74, 0.05, 0.05]
    ls = [0.27, 0.35, 0.22, 0.9, 0.9]
    for (n, s), y, x, l in zip(cote, ps, xs, ls):
        _tex_ajuste(fig, x, bas + y * H, s, 13, l, va="center")


ONGLETS = [("schema", "Schéma"), ("temps", "Temporel"), ("bode", "Bode"),
           ("nyquist", "Nyquist"), ("black", "Black-Nichols"), ("evans", "Evans"),
           ("poles", "Pôles / zéros")]


def trace_onglet(fig, an, cle):
    """Trace un onglet complet dans la figure donnée."""
    fig.clear()
    fig.set_layout_engine("none" if cle == "schema" else "constrained")
    if cle == "schema":
        trace_schema(fig, an)
    elif cle == "temps":
        if an.cmd_a_part:
            a, b = fig.subplots(2, 1, sharex=True, gridspec_kw={"height_ratios": [2, 1]})
            trace_temps(a, an, b)
            a.set_xlabel("")
        else:
            trace_temps(fig.subplots(), an)
    elif cle == "bode":
        a, b = fig.subplots(2, 1, sharex=True)
        trace_bode(a, b, an)
    else:
        {"nyquist": trace_nyquist, "black": trace_black, "evans": trace_evans,
         "poles": trace_poles}[cle](fig.subplots(), an)


class Curseur:
    """Clic gauche près d'une courbe : lecture des coordonnées. Clic droit : effacer."""

    def __init__(self, canvas, actif=lambda: True):
        self.c, self.actif, self.notes = canvas, actif, []
        canvas.mpl_connect("button_press_event", self.clic)

    def oublie(self):
        self.notes = []

    def clic(self, ev):
        if not self.actif() or ev.inaxes is None:
            return
        if ev.button == 3:
            for a in self.notes:
                try:
                    a.remove()
                except (ValueError, NotImplementedError):
                    pass
            self.notes = []
            return self.c.draw_idle()
        if ev.button != 1:
            return
        best = None
        for l in ev.inaxes.lines:
            if not hasattr(l, "infos"):
                continue
            x, y = (np.asarray(q, float) for q in l.get_data())
            pts = l.axes.transData.transform(np.column_stack([x, y]))
            # Point le plus proche sur chaque segment, avec interpolation
            a, d = pts[:-1], np.diff(pts, axis=0)
            with np.errstate(all="ignore"):
                n2 = np.sum(d * d, axis=1)
                q = np.clip(np.nan_to_num(np.sum(([ev.x, ev.y] - a) * d, axis=1) /
                                          np.where(n2 > 0, n2, 1)), 0, 1)
                r = np.hypot(*(a + q[:, None] * d - [ev.x, ev.y]).T)
            if not np.any(np.isfinite(r)):
                continue
            i = int(np.nanargmin(r))
            if best is None or r[i] < best[0]:
                best = (r[i], l, i, q[i], x, y)
        if best is None or best[0] > 25:
            return
        _, l, i, q, x, y = best
        it = lambda z: float(z[i] + q * (z[i + 1] - z[i]))
        X, Y = it(x), it(y)
        genre, nom, ext = l.infos
        e = it(ext) if ext is not None else None
        if genre == "temps":
            s = "t = %s s\ny = %s" % (fmt(X), fmt(Y))
        elif genre in ("gain", "phase"):
            s = "%s\n%s %s" % (ev.inaxes.figure.axes[-1].get_xlabel().split(" (")[0].replace(
                "Pulsation ω", "ω") + " = " + fmt(X), fmt(Y), "dB" if genre == "gain" else "°")
        elif genre == "complexe":
            s = "ω = %s rad/s\n%s %s %sj\n%s dB, %s°" % (
                fmt(e), fmt(X), "+" if Y >= 0 else "-", fmt(abs(Y)),
                fmt(20 * math.log10(math.hypot(X, Y) or 1e-300)), fmt(math.degrees(math.atan2(Y, X))))
        elif genre == "black":
            s = "ω = %s rad/s\n%s°, %s dB" % (fmt(e), fmt(X), fmt(Y))
        else:
            m = math.hypot(X, Y)
            s = "%s = %s\n%s %s %sj\nξ = %s" % (nom, fmt(e), fmt(X), "+" if Y >= 0 else "-",
                                               fmt(abs(Y)), fmt(-X / m if m else 0, 3))
        nom = "BF" if genre == "evans" else nom
        ax = ev.inaxes
        droite = ev.x > ax.bbox.x0 + 0.75 * ax.bbox.width
        dessus = ev.y > ax.bbox.y0 + 0.8 * ax.bbox.height
        self.notes.append(ax.annotate(
            "%s\n%s" % (nom, s), (X, Y), xytext=(-12 if droite else 12, -14 if dessus else 12),
            textcoords="offset points", ha="right" if droite else "left",
            va="top" if dessus else "bottom", fontsize=8, zorder=20, annotation_clip=False,
            bbox=dict(boxstyle="round,pad=0.35", fc="#fffbe8", ec="#999999", lw=0.8),
            arrowprops=dict(arrowstyle="-", color="#999999")))
        self.notes[-1].set_in_layout(False)
        self.notes += ax.plot([X], [Y], "o", ms=6, color=l.get_color(), mec=ENCRE, zorder=19)
        self.c.draw_idle()


# ============================================================================
#  8. RAPPORT (PDF ET IMPRESSION), EXPORTS
# ============================================================================

A4 = (8.27, 11.69)
PAGES = [("schema", "Synthèse et schéma-bloc"), ("temps", "Réponses temporelles"),
         ("bode", "Diagramme de Bode"), ("nyqblack", "Nyquist et Black-Nichols"),
         ("evans", "Lieu d'Evans, pôles et zéros"), ("resultats", "Résultats détaillés"),
         ("notes", "Notes")]


def _saisie(p):
    """Rappel des données saisies."""
    corr = ", ".join("%s = %s" % (c, p["corr"].get(c, d)) for c, _, d in CORRECTEURS[p["type"]])
    if p["mode"] == "dessin":
        r = []
        for b in p["dessin"]["blocs"]:
            v = params_bloc(b)
            if b["type"] == "C":
                r.append("%s : %s, K = %s%s" % (nom_bloc(b), p["type"], p["K"],
                                                ", " + corr if corr else ""))
            elif v and b["type"] != "som":
                r.append("%s : %s" % (nom_bloc(b), ", ".join("%s = %s" % x for x in v.items())))
        r = [" ; ".join(r)]
        return r + (["Paramètres : " + p["params"]] if p["params"].strip() else [])
    r = ["G = " + p["G"], "Retard pur = %s s" % p["retard"], "H = " + p["H"],
         "Correcteur %s : K = %s%s" % (p["type"], p["K"], ", " + corr if corr else "")]
    if p["params"].strip():
        r.append("Paramètres : " + " ; ".join(p["params"].split("\n")))
    return r


def _ecrire_blocs(blocs, page, y, neuve):
    """Compose les blocs de résultats dans des pages A4."""
    def place(h):
        nonlocal page, y
        if y - h < 0.07:
            page, y = neuve(), 0.90
    i = 0
    for genre, c in blocs:
        if genre == "h":
            suite = blocs[i + 1] if i + 1 < len(blocs) else ("p", "")
            besoin = 0.017 * (min(len(suite[1]), 6) if suite[0] == "t" else 2)
            place(0.035 + besoin)
            y -= 0.014
            page.text(0.09, y, c, fontsize=11, fontweight="bold", va="top")
            y -= 0.024
        elif genre == "t":
            nc = len(c[0])
            x0 = 0.38 if nc <= 4 and max(len(l[0]) for l in c) > 16 else 0.14
            pas = min(0.17, (0.92 - 0.09 - x0) / max(nc - 1, 1))
            for j, l in enumerate(c):
                place(0.017)
                for q, s in enumerate(l):
                    page.text(0.09 + (x0 - 0.0 + pas * (q - 1) if q else 0), y, s, va="top",
                              fontsize=8.5 if nc < 7 else 6.5, color=ENCRE2 if j == 0 else ENCRE)
                y -= 0.017
                if j == 0:
                    page.add_artist(matplotlib.lines.Line2D(
                        [0.09, 0.92], [y + 0.002] * 2, color=GRILLE, lw=0.8))
        else:
            for l in textwrap.wrap(("✔ " if genre == "ok" else "✘ " if genre == "bad" else "") + c,
                                   100) or [""]:
                place(0.017)
                page.text(0.09, y, l, va="top", fontsize=9,
                          fontweight="normal" if genre == "p" else "bold",
                          color={"ok": "#006c10", "bad": "#b3202a"}.get(genre, ENCRE))
                y -= 0.017
        i += 1
    return page, y


def pages_rapport(an, choix=None):
    """Liste de figures A4 portrait."""
    p, figs = an.p, []
    choix = choix or [k for k, _ in PAGES]

    def neuve():
        f = Figure(figsize=A4, facecolor="white")
        f.text(0.09, 0.955, p["titre"], fontsize=11, fontweight="bold", parse_math=False)
        f.add_artist(matplotlib.lines.Line2D([0.09, 0.92], [0.945] * 2, color="#257de0", lw=1.5))
        figs.append(f)
        return f

    for cle, _ in PAGES:
        if cle not in choix:
            continue
        if cle == "schema":
            f = neuve()
            trace_schema(f, an, 0.575, 0.935)
            y = 0.56
            f.text(0.09, y, "Données", fontsize=11, fontweight="bold")
            for l in _saisie(p):
                for q in textwrap.wrap(l, 105)[:4]:
                    y -= 0.017
                    f.text(0.09, y, q, fontsize=9, parse_math=False)
            B = an.compte_rendu()
            fin = [i for i, b in enumerate(B) if b[0] == "h"]
            _ecrire_blocs(B[:fin[3]], f, y - 0.012, neuve)
        elif cle == "temps":
            f = neuve()
            gs = f.add_gridspec(2, 1, left=0.12, right=0.93, top=0.90, bottom=0.09, hspace=0.28)
            if an.cmd_a_part:
                trace_temps(f.add_subplot(gs[0]), an, f.add_subplot(gs[1]))
            else:
                trace_temps(f.add_axes([0.12, 0.40, 0.81, 0.50]), an)
        elif cle == "bode":
            f = neuve()
            a, b = f.subplots(2, 1, sharex=True, gridspec_kw=dict(
                left=0.12, right=0.93, top=0.90, bottom=0.09, hspace=0.12))
            trace_bode(a, b, an)
        elif cle in ("nyqblack", "evans"):
            f = neuve()
            a, b = f.subplots(2, 1, gridspec_kw=dict(
                left=0.12, right=0.93, top=0.90, bottom=0.07, hspace=0.25))
            if cle == "evans":
                trace_evans(a, an)
                trace_poles(b, an)
            else:
                trace_nyquist(a, an)
                trace_black(b, an)
        elif cle == "resultats":
            _ecrire_blocs(an.compte_rendu(), neuve(), 0.925, neuve)
        elif cle == "notes" and p["notes"].strip():
            f, y = neuve(), 0.92
            f.text(0.09, y, "Notes", fontsize=12, fontweight="bold", va="top")
            y -= 0.03
            for l in p["notes"].splitlines():
                for q in textwrap.wrap(l, 95) or [""]:
                    if y < 0.08:
                        f, y = neuve(), 0.92
                    f.text(0.09, y, q, fontsize=10, va="top", parse_math=False)
                    y -= 0.019
    for i, f in enumerate(figs):
        g = " - ".join(x for x in (p["auteur"], p["date"]) if x)
        f.text(0.09, 0.03, g, fontsize=8, color=ENCRE2, parse_math=False)
        f.text(0.92, 0.03, "Page %d / %d" % (i + 1, len(figs)), fontsize=8, color=ENCRE2, ha="right")
    return figs


def exporter_pdf(chemin, an, choix=None):
    figs = pages_rapport(an, choix)
    if not figs:
        raise ErreurSaisie("Aucune page à produire (les notes sont vides).")
    with PdfPages(chemin, metadata={"Title": an.p["titre"], "Author": an.p["auteur"],
                                    "Creator": APP_TITRE}) as pdf:
        for f in figs:
            pdf.savefig(f)
    return len(figs)


def exporter_csv(chemin, an, quoi):
    """CSV pour tableur français : séparateur « ; », virgule décimale."""
    if quoi == "temps":
        t, u, res = an.temps()
        res = {k: y for k, y in res.items() if y is not None}
        tete = ["t (s)", "Entrée"] + [an.infos[k][1] for k in res]
        cols = [t, u] + list(res.values())
    else:
        w = np.geomspace(an.wmin, an.wmax, 1000)
        tete, cols = ["ω (rad/s)", "f (Hz)"], [w, w / 2 / math.pi]
        for k in an.voir:
            with np.errstate(all="ignore"):
                cols += [20 * np.log10(np.abs(an.sys[k].H(w))), an.sys[k].phase(w)]
            tete += [an.infos[k][1] + " - gain (dB)", an.infos[k][1] + " - phase (°)"]
    with open(chemin, "w", newline="", encoding="utf-8-sig") as f:
        e = csv.writer(f, delimiter=";")
        e.writerow(tete)
        for l in zip(*cols):
            e.writerow([("%.8g" % x).replace(".", ",") for x in l])


def importer_mesures(chemin):
    """Deux premières colonnes d'un fichier CSV/TXT : temps et mesure."""
    brut = open(chemin, "rb").read(20_000_000)
    try:
        txt = brut.decode("utf-8-sig")
    except UnicodeDecodeError:
        txt = brut.decode("latin-1")
    t, y = [], []
    for l in txt.splitlines():
        if ";" in l or "\t" in l:
            c = re.split(r"[;\t]", l)
        elif "," in l and "." in l or l.count(",") == 1 and not re.search(r"\s\S", l.strip()):
            c = l.split(",")
        else:
            c = l.split()
        try:
            a, b = (float(x.strip().replace(",", ".")) for x in c[:2])
        except ValueError:
            continue
        if math.isfinite(a) and math.isfinite(b):
            t.append(a)
            y.append(b)
    if len(t) < 2:
        raise ErreurSaisie("Aucune mesure trouvée : deux colonnes (temps ; valeur) sont attendues.")
    pas = max(1, len(t) // 5000)
    return {"t": t[::pas], "y": y[::pas]}


AIDE = [
    ("h", "Saisir une fonction de transfert"),
    ("p", "Utilisez la variable p (ou s). Exemples : 10/(p(1+0.1p)) ; (1+0,5p)/(1+p)^2 ; "
          "[1 2]/[1 3 5] (coefficients par puissances décroissantes)."),
    ("p", "Le signe × est facultatif, et la virgule décimale est acceptée. Les opérations "
          "s'effectuent de gauche à droite : 1/2p vaut (1/2)·p ; écrivez 1/(2p) pour 1 sur 2p."),
    ("p", "Paramètres : écrivez « Km=2; T=0.1 » dans le champ Paramètres, puis utilisez Km et T "
          "dans les expressions. Écrivez T*p et non Tp."),
    ("h", "Boucle standard"),
    ("p", "Boucle ouverte (BO) : C·G·H. Boucle fermée (BF) : S/E = C·G / (1 + C·G·H). "
          "L'écart est ε = E - H·S. La perturbation D s'ajoute à l'entrée du procédé."),
    ("p", "Cochez les systèmes à tracer : ils apparaissent dans les onglets Temporel et Bode. "
          "Nyquist, Black-Nichols et Evans portent toujours sur la boucle ouverte."),
    ("h", "Dessiner son propre schéma"),
    ("p", "Onglet Éditeur : glissez les blocs de la bibliothèque sur la feuille, puis tirez une "
          "liaison depuis le rond bleu d'une sortie jusqu'à une entrée. Une sortie peut alimenter "
          "plusieurs blocs. Dès la première modification, l'analyse porte sur votre schéma ; la "
          "liste Structure permet de revenir à la boucle standard."),
    ("p", "Le schéma doit contenir une entrée E et une sortie S. Le bloc Correcteur C(p) reprend "
          "les réglages du panneau de gauche (curseur de gain et assistant compris). Trois sondes "
          "au plus ajoutent leurs courbes aux onglets Temporel et Bode."),
    ("p", "L'étiquette BO marque l'endroit où la boucle est ouverte pour Bode, Nyquist, Black-Nichols, "
          "Evans et les marges. Clic droit sur une liaison pour la déplacer. Les autres boucles "
          "restent fermées."),
    ("p", "Tous les blocs sont linéaires : saturations, seuils et hystérésis ne sont pas traités."),
    ("h", "Graphiques"),
    ("p", "Clic gauche près d'une courbe : lecture des valeurs. Clic droit : effacer les lectures. "
          "La barre d'outils permet de zoomer, de déplacer et de revenir à la vue initiale."),
    ("p", "Onglet Temporel : les cases au-dessus du graphique affichent ou masquent chaque courbe, "
          "et l'échelle s'adapte à celles qui restent. Le rapport PDF suit ce choix."),
    ("p", "« Mémoriser » conserve le réglage actuel en trait interrompu pour le comparer aux "
          "suivants (3 au maximum)."),
    ("h", "Retard pur"),
    ("p", "Les réponses en fréquence et les marges utilisent le retard exact. Les pôles, Routh, "
          "Evans et les réponses temporelles de la BF utilisent une approximation de Padé, dont "
          "l'ordre se règle dans le menu Affichage."),
    ("h", "Abaque de Black"),
    ("p", "Les contours donnent le gain de H·S/E, donc celui de S/E si le retour est unitaire. "
          "Le contour à 2,3 dB est mis en évidence."),
]

BARRE_OUTILS = [
    ("Home", "Vue initiale", "home", "home"), ("Back", "Vue précédente", "back", "back"),
    ("Forward", "Vue suivante", "forward", "forward"), (None, None, None, None),
    ("Pan", "Déplacer (bouton gauche), zoomer (bouton droit)", "move", "pan"),
    ("Zoom", "Zoomer sur un rectangle", "zoom_to_rect", "zoom"), (None, None, None, None),
    ("Save", "Enregistrer l'image (PNG, SVG, PDF...)", "filesave", "save_figure")]

_CONFIG = os.path.join(os.path.expanduser("~"), ".analysys.json")


def recents_lire():
    try:
        with open(_CONFIG, encoding="utf-8") as f:
            return [x for x in json.load(f)["recents"] if isinstance(x, str)
                    and os.path.exists(x)][:8]
    except (OSError, ValueError, KeyError, TypeError):
        return []


def recents_ajouter(chemin):
    chemin = os.path.abspath(chemin)
    try:
        r = [chemin] + [x for x in recents_lire() if x != chemin]
        with open(_CONFIG, "w", encoding="utf-8") as f:
            json.dump({"recents": r[:8]}, f, ensure_ascii=False)
    except OSError:
        pass


def identite_windows(suffixe):
    """Permet à Windows d'afficher l'icône de l'application dans la barre des tâches."""
    if sys.platform.startswith("win"):
        try:
            import ctypes
            ctypes.windll.shell32.SetCurrentProcessExplicitAppUserModelID("AnalySys." + suffixe)
        except (AttributeError, OSError):
            pass


def gain_curseur(base, x):
    """Gain correspondant à la position x (-1 à 1) du curseur : base/10 à base×10."""
    return "%.3g" % (base * 10 ** x)


# ============================================================================
#  9. SCHÉMA DESSINÉ : bibliothèque de blocs et mise en équations
# ============================================================================


class ErreurSchema(ErreurSaisie):
    """Erreur dans le schéma dessiné ; `bloc` désigne le bloc à corriger."""

    def __init__(self, texte, bloc=None):
        super().__init__("Schéma : " + texte)
        self.bloc = bloc


def _ordre1(v):
    return [v["K"]], [UN, v["T"]]


def _ordre2(v):
    return [v["K"]], [UN, 2 * v["xi"] / v["w0"], 1 / v["w0"] ** 2]


def _pid(v):
    n, d = ([UN, v["Ti"]], [ZERO, v["Ti"]]) if v["Ti"] else ([UN], [UN])
    fil = [UN, v["Td"] / v["N"]] if v["N"] else [UN]
    n, d = p_add(p_mul(n, fil), p_mul([ZERO, v["Td"]], d)), p_mul(d, fil)
    return p_ech(n, v["K"]), d


# type -> (groupe, nom, symbole, paramètres (clé, libellé, défaut), calcul)
# Un libellé terminé par « > 0 » ou « ≥ 0 » impose cette condition.
BLOCS = {
    "E": ("Signaux", "Entrée E", "E", [], None),
    "S": ("Signaux", "Sortie S", "S", [], None),
    "D": ("Signaux", "Perturbation D", "D", [], None),
    "sonde": ("Signaux", "Sonde de mesure", "◉", [], None),
    "som": ("Opérateurs", "Sommateur", "+ −", [
        ("g", "Entrée de gauche", "+"), ("b", "Entrée du bas", "−"),
        ("h", "Entrée du haut", "aucune")], None),
    "gain": ("Opérateurs", "Gain", "K", [("K", "Gain K", "2")], lambda v: ([v["K"]], [UN])),
    "C": ("Correcteurs", "Correcteur C(p)", "C(p)", [], None),
    "pi": ("Correcteurs", "PI", "PI", [("K", "Gain K", "1"), ("Ti", "Ti (s) > 0", "0.5")],
           lambda v: _pid(dict(v, Td=ZERO, N=ZERO))),
    "pid": ("Correcteurs", "PID", "PID", [
        ("K", "Gain K", "1"), ("Ti", "Ti (s), 0 = sans intégrale ≥ 0", "0.5"),
        ("Td", "Td (s) ≥ 0", "0.1"), ("N", "Filtre N, 0 = idéal ≥ 0", "10")], _pid),
    "avr": ("Correcteurs", "Avance / retard", "Av/Ret", [
        ("K", "Gain K", "1"), ("a", "a (avance si a > 1) > 0", "4"), ("T", "T (s) > 0", "0.1")],
        lambda v: ([v["K"], v["K"] * v["a"] * v["T"]], [UN, v["T"]])),
    "int": ("Dynamique", "Intégrateur", "K/p", [("K", "Gain K", "1")],
            lambda v: ([v["K"]], [ZERO, UN])),
    "der": ("Dynamique", "Dérivateur", "Kp", [
        ("K", "Gain K", "0.1"), ("T", "Filtre T (s), 0 = idéal ≥ 0", "0.01")],
        lambda v: ([ZERO, v["K"]], [UN, v["T"]])),
    "o1": ("Dynamique", "1er ordre", "K/(1+Tp)", [
        ("K", "Gain K", "1"), ("T", "Constante T (s) ≥ 0", "0.5")], _ordre1),
    "o2": ("Dynamique", "2e ordre", "ω0, ξ", [
        ("K", "Gain K", "1"), ("w0", "ω0 (rad/s) > 0", "10"), ("xi", "Amortissement ξ", "0.4")],
        _ordre2),
    "ret": ("Dynamique", "Retard pur", "e^-Tp", [("T", "Retard T (s) ≥ 0", "0.2")], None),
    "ft": ("Dynamique", "Fonction de transfert", "N/D", [
        ("F", "F(p)", "(1+0.2p)/(1+p+p^2)")], None),
    "pre": ("Composants", "Préactionneur", "Ampli", [
        ("K", "Gain K", "10"), ("T", "Constante T (s) ≥ 0", "0.005")], _ordre1),
    "mcc": ("Composants", "Moteur CC (vitesse)", "MCC", [
        ("K", "Gain Km (rad/s/V)", "2"), ("Tm", "Tm mécanique (s) ≥ 0", "0.2"),
        ("Te", "Te électrique (s) ≥ 0", "0.01")],
        lambda v: ([v["K"]], p_mul([UN, v["Tm"]], [UN, v["Te"]]))),
    "red": ("Composants", "Réducteur", "1/r", [("r", "Rapport de réduction r > 0", "20")],
            lambda v: ([1 / v["r"]], [UN])),
    "cap": ("Composants", "Capteur", "Capt.", [
        ("K", "Sensibilité K", "0.1"), ("T", "Constante T (s) ≥ 0", "0")], _ordre1),
}
SIGNES = ["+", "−", "aucune"]
COULEUR_GROUPE = {"Signaux": "#666666", "Opérateurs": "#6a4ce2", "Correcteurs": "#d6538a",
                  "Dynamique": "#009a7c", "Composants": "#c96a10"}
MAX_BLOCS = 40
SONDES = ("G", "ERR", "CMD")        # emplacements de courbe attribués aux sondes 1, 2, 3
SANS_ENTREE, SANS_SORTIE = ("E", "D"), ("S", "sonde")


def params_bloc(b):
    return {c: b["params"].get(c, d) for c, _, d in BLOCS[b["type"]][3]}


def nom_bloc(b):
    return b.get("nom") or BLOCS[b["type"]][1]


def entrees_bloc(b):
    """Clés des entrées d'un bloc, avec leur signe."""
    if b["type"] in SANS_ENTREE:
        return {}
    if b["type"] == "som":
        return {k: s for k, s in params_bloc(b).items() if s != "aucune"}
    return {"e": "+"}


def ft_bloc(b, noms, projet=None):
    """(numérateur, dénominateur, retard) exacts d'un bloc."""
    t, v = b["type"], params_bloc(b)
    try:
        if t == "som":
            return [UN], [UN], ZERO
        if t == "C":
            return correcteur(projet, noms) + (ZERO,)
        if t == "ft":
            return lire_ft(v["F"], noms, "F(p)") + (ZERO,)
        x = {}
        for c, lab, _ in BLOCS[t][3]:
            strict = lab.endswith("> 0")
            x[c] = lire_nb(v[c], noms, lab.rsplit(" ", 2)[0] if lab[-3:] in ("> 0", "≥ 0") else lab,
                           0 if strict or lab.endswith("≥ 0") else None, strict)
        if t == "ret":
            return [UN], [UN], x["T"]
        return p_simplifie(*BLOCS[t][4](x)) + (ZERO,)
    except ErreurSaisie as e:
        raise ErreurSchema("%s : %s" % (nom_bloc(b), e), b["id"])


def verifie_bloc(b, noms):
    """Contrôle les réglages d'un bloc (dialogue d'édition)."""
    if BLOCS[b["type"]][3]:
        ft_bloc(b, noms)


def dessin_vide():
    return {"blocs": [], "liens": [], "coupure": None}


def dessin_valide(d):
    """Ne conserve que les éléments cohérents d'un schéma lu sur disque."""
    r, vus = dessin_vide(), set()
    if not isinstance(d, dict):
        return r
    for b in d.get("blocs") or []:
        try:
            q = {"id": int(b["id"]), "type": b["type"], "x": float(b["x"]), "y": float(b["y"]),
                 "params": {str(k): str(v) for k, v in b.get("params", {}).items()},
                 "nom": str(b.get("nom", ""))[:60], "inv": bool(b.get("inv"))}
        except (KeyError, TypeError, ValueError, AttributeError):
            continue
        if q["type"] not in BLOCS or q["id"] in vus or len(vus) >= MAX_BLOCS or not (
                abs(q["x"]) < 1e5 and abs(q["y"]) < 1e5):
            continue
        if q["type"] == "som":
            q["params"] = {k: v if v in SIGNES else "+" for k, v in params_bloc(q).items()}
        vus.add(q["id"])
        r["blocs"].append(q)
    ports = {b["id"]: entrees_bloc(b) for b in r["blocs"]}
    typ = {b["id"]: b["type"] for b in r["blocs"]}
    pris = set()
    for l in d.get("liens") or []:
        try:
            q = {"de": l["de"], "vers": l["vers"], "port": l["port"], "pli": None}
            if q["de"] not in vus or typ[q["de"]] in SANS_SORTIE or \
                    q["port"] not in ports[q["vers"]] or (q["vers"], q["port"]) in pris:
                continue
            if l.get("pli") and l["pli"][0] in ("x", "y"):
                q["pli"] = [l["pli"][0], float(l["pli"][1])]
        except (KeyError, TypeError, ValueError, IndexError):
            continue
        pris.add((q["vers"], q["port"]))
        r["liens"].append(q)
    c = d.get("coupure")
    if isinstance(c, list) and c in [list(x) for x in pris]:
        r["coupure"] = c
    return r


def schema(blocs, liens):
    """Écriture compacte d'un schéma : (id, type, x, y, params, nom, retourné)."""
    B = []
    for b in blocs:
        b = tuple(b) + ({}, "", False)[len(b) - 4:]
        B.append({"id": b[0], "type": b[1], "x": b[2], "y": b[3], "params": b[4], "nom": b[5],
                  "inv": b[6]})
    return {"blocs": B, "coupure": None, "liens": [
        {"de": l[0], "vers": l[1], "port": l[2] if len(l) > 2 else "e",
         "pli": l[3] if len(l) > 3 else None} for l in liens]}


def dessin_standard(p):
    """Traduit la boucle standard C, G, H en schéma modifiable."""
    B = [(1, "E", 0, 0), (2, "som", 90, 0), (3, "C", 200, 0),
         (4, "som", 310, 0, {"b": "aucune", "h": "+"}), (5, "D", 310, -90),
         (6, "ft", 430, 0, {"F": p["G"]}, "Procédé G")]
    L = [(1, 2, "g"), (2, 3), (3, 4, "g"), (5, 4, "h"), (4, 6)]
    fin, x = 6, 560
    if p["retard"].strip().replace(",", ".").strip("0.") != "":
        B.append((7, "ret", x + 30, 0, {"T": p["retard"]}))
        L.append((6, 7))
        fin, x = 7, x + 140
    B.append((8, "S", x + 40, 0))
    L.append((fin, 8))
    if p["H"].strip() == "1":
        L.append((fin, 2, "b"))
    else:
        B.append((9, "ft", 310, 110, {"F": p["H"]}, "Retour H", True))
        L += [(fin, 9), (9, 2, "b")]
    return schema(B, L)


# ---- polynômes à coefficients entiers : déterminant de Bareiss ------------------


def _z_mul(a, b):
    if not a or not b:
        return []
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    return r


def _z_sous(a, b):
    n = max(len(a), len(b))
    r = [(a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0) for i in range(n)]
    while r and r[-1] == 0:
        r.pop()
    return r


def _z_div(a, b):
    """Division exacte dans Z[p]."""
    if b == [1] or not a:
        return a
    a, q = list(a), [0] * (len(a) - len(b) + 1)
    for d in range(len(q) - 1, -1, -1):
        q[d] = a[d + len(b) - 1] // b[-1]
        if q[d]:
            for i, y in enumerate(b):
                a[d + i] -= q[d] * y
    return q


def _z_det(M):
    M, n, signe, prec = [list(l) for l in M], len(M), 1, [1]
    for k in range(n - 1):
        piv = [i for i in range(k, n) if M[i][k]]
        if not piv:
            return []
        i = min(piv, key=lambda i: (len(M[i][k]), sum(map(len, M[i]))))
        if i != k:
            M[i], M[k], signe = M[k], M[i], -signe
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                x = _z_mul(M[i][j], M[k][k])
                if M[i][k] and M[k][j]:
                    x = _z_sous(x, _z_mul(M[i][k], M[k][j]))
                M[i][j] = _z_div(x, prec)
        prec = M[k][k]
    r = M[-1][-1] if n else [1]
    return [signe * x for x in r]


class Equations:
    """Équations linéaires d'un schéma : pour chaque bloc, D(p)·y = N(p)·Σ ± entrées."""

    def __init__(self, dessin, projet, noms):
        self.B = {b["id"]: b for b in dessin["blocs"]}
        self.liens = dessin["liens"]
        self.F = {}
        self.projet, self.noms = projet, noms
        self.facteur_C = 1
        par = lambda t: [b["id"] for b in dessin["blocs"] if b["type"] == t]
        if not self.B:
            raise ErreurSchema("la feuille est vide. Glissez des blocs depuis la bibliothèque.")
        for t, n in (("E", "Entrée E"), ("S", "Sortie S")):
            if len(par(t)) != 1:
                raise ErreurSchema(("il manque le bloc « %s »." if not par(t) else
                                    "un seul bloc « %s » est permis.") % n)
        for t, n, m in (("D", "Perturbation D", 1), ("C", "Correcteur C(p)", 1),
                        ("sonde", "Sonde de mesure", 3)):
            if len(par(t)) > m:
                raise ErreurSchema("%d bloc(s) « %s » au maximum." % (m, n), par(t)[-1])
        self.E, self.S = par("E")[0], par("S")[0]
        self.D = (par("D") or [None])[0]
        self.C = (par("C") or [None])[0]
        self.sondes = sorted(par("sonde"))

    def ft(self, i):
        if i not in self.F:
            self.F[i] = ft_bloc(self.B[i], self.noms, self.projet)
        n, d, T = self.F[i]
        return (p_ech(n, Fraction(self.facteur_C)) if i == self.C else n), d, T

    def source(self, i, port):
        """Bloc relié à une entrée ; signale une entrée laissée en l'air."""
        for l in self.liens:
            if l["vers"] == i and l["port"] == port:
                return l["de"]
        q = {"g": " de gauche", "b": " du bas", "h": " du haut"}.get(port, "")
        raise ErreurSchema("l'entrée%s de « %s » n'est pas reliée." % (q, nom_bloc(self.B[i])), i)

    def amont(self, cible, coupe=None):
        """Blocs dont dépend `cible`, sans traverser le lien coupé."""
        vus, pile = [], [cible]
        while pile:
            i = pile.pop()
            if i in vus:
                continue
            vus.append(i)
            for port in entrees_bloc(self.B[i]):
                if (i, port) != coupe:
                    pile.append(self.source(i, port))
        return vus

    def _systeme(self, src, cible, coupe):
        """Inconnues et lignes (d, n, retard, [(signe, source)], [signes de src])."""
        ids = self.amont(cible, coupe)
        inc = [i for i in ids if self.B[i]["type"] not in SANS_ENTREE]
        rows = []
        for i in inc:
            n, d, T = ([UN], [UN], ZERO) if self.B[i]["type"] in SANS_SORTIE else self.ft(i)
            ent, exc = [], 0
            for port, s in entrees_bloc(self.B[i]).items():
                sg = -1 if s == "−" else 1
                if (i, port) == coupe:
                    exc += sg if src == "coupe" else 0
                    continue
                j = self.source(i, port)
                if j in inc:
                    ent.append((sg, inc.index(j)))
                elif j == src:
                    exc += sg
            rows.append((n, d, T, ent, exc))
        return inc, rows

    def transfert(self, cle, src, cible, coupe=None, signe=1, ordre=4):
        """Systeme cible/src, et polynôme caractéristique non simplifié."""
        if cible == src:
            return Systeme(cle, [Fraction(signe)], [UN]), [UN]
        inc, rows = self._systeme(src, cible, coupe)
        if cible not in inc:
            return Systeme(cle, [ZERO], [UN]), [UN]
        N, M, col = len(inc), [], []
        for q, (n, d, T, ent, exc) in enumerate(rows):
            pn, pd = pade(T, ordre)
            a, b = p_mul(d, pd), p_mul(n, pn)
            m = math.lcm(*[x.denominator for x in a + b])
            a, b = [int(x * m) for x in a], [int(x * m) for x in b]
            b = b if any(b) else []
            l = [[] for _ in range(N)]
            l[q] = a
            for sg, j in ent:
                l[j] = _z_sous(l[j], [sg * x for x in b])
            M.append(l)
            col.append([exc * x for x in b] if exc else [])
        det = _z_det(M)
        if not det:
            raise ErreurSchema("boucle algébrique singulière (1 + BO = 0).")
        k = inc.index(cible)
        num = _z_det([[col[i] if j == k else x for j, x in enumerate(l)]
                      for i, l in enumerate(M)]) or [0]
        f = lambda a: p_net([Fraction(x) for x in a])
        num, det = p_ech(f(num), Fraction(signe)), f(det)
        if len(det) - 1 > 2 * DEGRE_MAX:
            raise ErreurSchema("ordre total trop élevé (maximum %d)." % (2 * DEGRE_MAX))
        retards = [T for _, _, T, _, _ in rows if T]
        if not retards:
            return Systeme(cle, num, det), det

        # Retards : réponse harmonique exacte, et retard commun mis en facteur
        def freq(jw):
            jw = np.asarray(jw, complex)
            z = jw.ravel()
            A = np.zeros((len(z), N, N), complex)
            Y = np.zeros((len(z), N, 1), complex)
            for q, (n, d, T, ent, exc) in enumerate(rows):
                b = p_val(n, z) * np.exp(-z * float(T))
                a = p_val(d, z)
                e = np.maximum(np.maximum(np.abs(a), np.abs(b)), 1e-300)
                a, b = a / e, b / e
                A[:, q, q] += a
                for sg, j in ent:
                    A[:, q, j] -= sg * b
                Y[:, q, 0] = exc * b
            try:
                r = np.linalg.solve(A, Y)[:, k, 0]
            except np.linalg.LinAlgError:
                r = np.array([self._resout(x, y, k) for x, y in zip(A, Y)])
            return signe * r.reshape(jw.shape)

        n, d, commun = num, det, ZERO
        for T in retards:
            pn, pd = pade(T, ordre)
            q, r = p_divmod(n, pn)
            if r == [ZERO]:
                n, d, commun = q, p_mul_libre(d, [UN]), commun + T
                n = p_mul_libre(n, pd)
        s = Systeme(cle, n, d, commun)
        w = np.geomspace(1e-2, 1e2, 9) / float(max(retards))
        with np.errstate(all="ignore"):
            x, y = s.H(w), freq(1j * w)
        ok = np.isfinite(x) & np.isfinite(y)
        if not np.all(np.abs(x - y)[ok] <= 1e-7 * np.abs(y)[ok]):
            s = Systeme(cle, n, d, commun, freq)
        return s, det

    @staticmethod
    def _resout(a, y, k):
        try:
            return np.linalg.solve(a, y)[k, 0]
        except np.linalg.LinAlgError:
            return complex(np.nan, np.nan)

    def coupure(self, choix):
        """Lien (bloc, port) où ouvrir la boucle. `choix` est la demande de l'utilisateur."""
        ids = self.amont(self.S)
        cycle = [l for l in self.liens if l["vers"] in ids and l["de"] in ids
                 and l["vers"] in self.amont(l["de"])]
        if not cycle:
            return None, False
        if choix and any([l["vers"], l["port"]] == list(choix) for l in cycle):
            return tuple(choix), True
        dist, front = {self.E: 0}, [self.E]
        while front:
            i = front.pop(0)
            for l in self.liens:
                if l["de"] == i and l["vers"] not in dist:
                    dist[l["vers"]] = dist[i] + 1
                    front.append(l["vers"])

        def rang(l):
            b = self.B[l["vers"]]
            s = entrees_bloc(b)[l["port"]]
            return (b["type"] != "som", dist.get(l["vers"], 999), s != "−", -dist.get(l["de"], 0))
        l = min(cycle, key=rang)
        return (l["vers"], l["port"]), False


def p_mul_libre(a, b):
    """Produit de polynômes sans limite de degré."""
    r = [ZERO] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return p_net(r)


EXEMPLES.update({
    "Schéma dessiné : asservissement de position à deux boucles": {
        "mode": "dessin", "type": "Proportionnel", "K": "8", "voir": ["BF", "G"],
        "dessin": schema([
            (1, "E", 0, 0, {}, "Consigne"), (2, "som", 90, 0), (3, "C", 200, 0, {}, "Position"),
            (4, "som", 310, 0), (5, "pi", 430, 0, {"K": "2", "Ti": "0.2"}, "PI vitesse"),
            (6, "mcc", 590, 0, {}, "Moteur"), (7, "int", 760, 0, {}, "Intégration"),
            (8, "S", 880, 0, {}, "Angle"), (9, "gain", 520, 100, {"K": "0.5"}, "Tachymètre", True),
            (10, "sonde", 790, -80, {}, "Vitesse")],
            [(1, 2, "g"), (2, 3), (3, 4, "g"), (4, 5), (5, 6), (6, 7), (7, 8), (6, 9),
             (9, 4, "b"), (7, 2, "b", ["y", 170]), (6, 10)])},
    "Schéma dessiné : compensation de perturbation": {
        "mode": "dessin", "type": "PI", "corr": {"Ti": "0.6"}, "K": "1.5", "voir": ["BF"],
        "pert": True, "pert_amp": "1", "pert_t": "3",
        "dessin": schema([
            (1, "E", 0, 0), (2, "som", 90, 0), (3, "C", 200, 0),
            (4, "som", 320, 0, {"b": "aucune", "h": "−"}),
            (5, "o1", 440, 0, {"K": "2", "T": "0.1"}, "Vanne"),
            (6, "som", 560, 0, {"b": "aucune", "h": "+"}),
            (7, "o1", 680, 0, {"K": "1", "T": "0.6"}, "Procédé"), (8, "S", 810, 0),
            (9, "D", 560, -170), (10, "gain", 430, -80, {"K": "0.4"}, "Compensation", True)],
            [(1, 2, "g"), (2, 3), (3, 4, "g"), (4, 5), (5, 6, "g"), (6, 7), (7, 8), (7, 2, "b"),
             (9, 6, "h"), (9, 10), (10, 4, "h")])},
    "Schéma dessiné : régulation avec retard et capteur": {
        "mode": "dessin", "type": "PI", "corr": {"Ti": "8"}, "K": "1.2", "voir": ["BF", "BO"],
        "dessin": schema([
            (1, "E", 0, 0), (2, "som", 90, 0), (3, "C", 200, 0), (4, "ret", 320, 0, {"T": "1.5"}),
            (5, "o1", 450, 0, {"K": "1.5", "T": "8"}, "Four"), (6, "S", 600, 0),
            (7, "cap", 320, 100, {"K": "1", "T": "0.5"}, "Thermocouple", True)],
            [(1, 2, "g"), (2, 3), (3, 4), (4, 5), (5, 6), (5, 7), (7, 2, "b")])},
})

# ============================================================================
#  10. ÉDITEUR DE SCHÉMA (indépendant de la bibliothèque graphique)
# ============================================================================

_EXPOSANTS = str.maketrans("0123456789", "⁰¹²³⁴⁵⁶⁷⁸⁹")


def _uni_poly(a, v):
    r = ""
    for i, c in enumerate(a):
        if c == 0:
            continue
        x = fmt(abs(float(c)), 4)
        mon = "" if i == 0 else v + ("" if i == 1 else str(i).translate(_EXPOSANTS))
        r += ("-" if c < 0 and not r else " - " if c < 0 else " + " if r else "") + (
            mon if x == "1" and mon else x + mon)
    return r or "0"


_textes = {}


def texte_bloc(b, params, var):
    """(ligne du haut, ligne du bas ou None) à écrire dans le bloc."""
    t = b["type"]
    if t == "C":
        return "C(%s)" % var, None
    if t in ("E", "S", "D", "sonde", "som"):
        return BLOCS[t][2], None
    cle = (t, tuple(sorted(b["params"].items())), params, var)
    if cle not in _textes:
        if len(_textes) > 2000:
            _textes.clear()
        try:
            n, d, T = ft_bloc(b, lire_parametres(params))
            if T:
                r = "e", "-%s%s" % (fmt(float(T), 3), var)
            else:
                k = next(x for x in d if x)
                n, d = [x / k for x in n], [x / k for x in d]
                r = _uni_poly(n, var), None if d == [UN] else _uni_poly(d, var)
                if max(len(x or "") for x in r) > 26:
                    r = "N(%s)" % var, "D(%s)" % var
        except (ErreurSaisie, ArithmeticError):
            r = "?", None
        _textes[cle] = r
    return _textes[cle]


def taille_bloc(b, params="", var="p"):
    t = b["type"]
    if t == "som":
        return 32, 32
    if t in ("E", "S", "D", "sonde"):
        return 44, 32
    n = max(len(x or "") for x in texte_bloc(b, params, var))
    return max(70, 10 * math.ceil((n * 7.4 + 18) / 10)), 48


def ports_bloc(b, params="", var="p"):
    """Entrées {clé: (x, y, dx, dy)} et sortie ; (dx, dy) est la direction sortante."""
    l, h = taille_bloc(b, params, var)
    x, y, s = b["x"], b["y"], -1 if b.get("inv") else 1
    e = {}
    for k in entrees_bloc(b):
        e[k] = {"b": (x, y + h / 2, 0, 1), "h": (x, y - h / 2, 0, -1)}.get(
            k, (x - s * l / 2, y, -s, 0))
    if b["type"] in SANS_SORTIE:
        return e, None
    if b["type"] == "D":
        return e, (x, y + h / 2, 0, 1)
    return e, (x + s * l / 2, y, s, 0)


def _nettoie(P):
    r = []
    for p in P:
        if r and abs(p[0] - r[-1][0]) < 0.01 and abs(p[1] - r[-1][1]) < 0.01:
            continue
        if len(r) >= 2 and (abs(r[-1][0] - r[-2][0]) < 0.01 and abs(p[0] - r[-1][0]) < 0.01 or
                            abs(r[-1][1] - r[-2][1]) < 0.01 and abs(p[1] - r[-1][1]) < 0.01):
            r[-1] = p
        else:
            r.append(p)
    return r


def _cout(P, rects):
    c, prec = 0.0, None
    for (x1, y1), (x2, y2) in zip(P[:-1], P[1:]):
        L = abs(x2 - x1) + abs(y2 - y1)
        if L < 0.01:
            continue
        d = ((x2 > x1) - (x2 < x1), (y2 > y1) - (y2 < y1))
        if prec and d != prec:
            c += 600 if (d[0] == -prec[0] and d[1] == -prec[1]) else 15
        prec = d
        c += L
        a, b, e, f = min(x1, x2), max(x1, x2), min(y1, y2), max(y1, y2)
        c += 2000 * sum(1 for g, h, i, j in rects if a < i and b > g and e < j and f > h)
    return c


def trace_lien(p1, p2, rects, pli=None):
    """Tracé à angles droits entre deux ports, en contournant les blocs."""
    x1, y1, a, b = p1
    x2, y2, c, d = p2
    q = 14
    if a and a == -c and (x2 - x1) * a > 0:         # ports face à face
        if abs(y1 - y2) < 0.01 and not pli:
            return [(x1, y1), (x2, y2)]
        q = min(14, (x2 - x1) * a / 2)
    xa, ya, xb, yb = x1 + q * a, y1 + q * b, x2 + q * c, y2 + q * d
    par_x = lambda x: [(x1, y1), (xa, ya), (x, ya), (x, yb), (xb, yb), (x2, y2)]
    par_y = lambda y: [(x1, y1), (xa, ya), (xa, y), (xb, y), (xb, yb), (x2, y2)]
    if pli:
        return _nettoie((par_x if pli[0] == "x" else par_y)(pli[1]))

    def essai(xs, ys):
        C = [par_x(x) for x in xs] + [par_y(y) for y in ys]
        return min(((_cout(P, rects), i, P) for i, P in enumerate(C)))
    m = essai([xb, xa, (xa + xb) / 2], [yb, ya, (ya + yb) / 2])
    if m[0] >= 600:
        m = min(m, essai([r[0] - 18 for r in rects] + [r[2] + 18 for r in rects],
                         [r[1] - 18 for r in rects] + [r[3] + 16 for r in rects]))
    return _nettoie(m[2])


def _divergence(P, Q):
    """Point où deux liaisons issues du même port se séparent."""
    i = j = 0
    cur = P[0]
    while i < len(P) - 1 and j < len(Q) - 1:
        a, b = P[i + 1], Q[j + 1]
        u, v = (a[0] - cur[0], a[1] - cur[1]), (b[0] - cur[0], b[1] - cur[1])
        la, lb = abs(u[0]) + abs(u[1]), abs(v[0]) + abs(v[1])
        if abs(u[0] * v[1] - u[1] * v[0]) > 1e-6 or u[0] * v[0] + u[1] * v[1] <= 0:
            return cur
        cur = a if la <= lb else b
        i += la <= lb + 1e-9
        j += lb <= la + 1e-9
    return None


def traces_liens(d, params="", var="p"):
    """Tracé de chaque lien (même ordre que d['liens'])."""
    B = {b["id"]: b for b in d["blocs"]}
    P = {i: ports_bloc(b, params, var) for i, b in B.items()}
    rects = []
    for b in d["blocs"]:
        l, h = taille_bloc(b, params, var)
        # Le nom écrit au-dessus ou au-dessous du bloc est aussi contourné
        haut = 18 if b["type"] in ("D", "sonde") and b.get("nom") else -2
        bas = 18 if b["type"] not in ("D", "sonde", "som", "E", "S") or (
            b.get("nom") and haut < 0) else -2
        rects.append((b["x"] - l / 2 + 2, b["y"] - h / 2 - haut, b["x"] + l / 2 - 2,
                      b["y"] + h / 2 + bas))
    return [trace_lien(P[l["de"]][1], P[l["vers"]][0][l["port"]], rects, l.get("pli"))
            for l in d["liens"]]


# Primitives : ("rect", x, y, l, h, fond, bord, épaisseur), ("rond", x, y, r, fond, bord, ép.),
# ("ligne", points, couleur, épaisseur, flèche, tirets),
# ("texte", x, y, texte, taille, couleur, ancre c/w/e, gras)


def primitives_schema(d, params="", var="p", sel=(), sel_lien=None, coupure=None, fautif=None,
                      ports=False, sous_c="", traces=None):
    r = []
    traces = traces or traces_liens(d, params, var)
    par_source = {}
    for i, (l, P) in enumerate(zip(d["liens"], traces)):
        c = "#257de0" if i == sel_lien else ENCRE
        r.append(("ligne", P, c, 2.6 if i == sel_lien else 1.6, True, False))
        par_source.setdefault(l["de"], []).append(P)
        if coupure and (l["vers"], l["port"]) == tuple(coupure):
            a, b = max(zip(P[:-1], P[1:]), key=lambda s: abs(s[1][0] - s[0][0]) + abs(
                s[1][1] - s[0][1]))
            r.append(("rect", (a[0] + b[0]) / 2 - 13, (a[1] + b[1]) / 2 - 8, 26, 16, "white",
                      "#c0262d", 1.4))
            r.append(("texte", (a[0] + b[0]) / 2, (a[1] + b[1]) / 2, "BO", 9, "#c0262d", "c", True))
    for G in par_source.values():
        pts = {_divergence(p, q) for i, p in enumerate(G) for q in G[i + 1:]} - {None}
        r += [("rond", x, y, 3.2, ENCRE, ENCRE, 1) for x, y in pts]
    for b in d["blocs"]:
        x, y, t = b["x"], b["y"], b["type"]
        l, h = taille_bloc(b, params, var)
        c = COULEUR_GROUPE[BLOCS[t][0]]
        ep = 1.8
        if b["id"] == fautif:
            c, ep = "#c0262d", 3
        if b["id"] in sel:
            r.append(("rect", x - l / 2 - 5, y - h / 2 - 5, l + 10, h + 10, "#dcebfb", "#257de0", 1))
        if t == "som":
            r.append(("rond", x, y, 16, "white", c, ep))
            for q in ((-7, -7), (-7, 7)):
                r.append(("ligne", [(x + q[0], y + q[1]), (x - q[0], y - q[1])], "#bbbbbb", 1, False,
                          False))
            for k, s in entrees_bloc(b).items():
                px, py, dx, dy = ports_bloc(b)[0][k]
                r.append(("texte", px + (dx * 13 if dx else 11), py + (dy * 11 if dy else -11), s, 13,
                          ENCRE, "c", True))
        elif t in ("E", "S", "D", "sonde"):
            r.append(("rect", x - l / 2, y - h / 2, l, h, "#f3f3f3", c, ep))
            r.append(("texte", x, y, BLOCS[t][2], 14, ENCRE, "c", True))
        else:
            r.append(("rect", x - l / 2, y - h / 2, l, h, "white", c, ep))
            a, q = texte_bloc(b, params, var)
            if t == "ret" and q:
                r.append(("texte", x - 3 * len(q), y + 3, "e", 15, ENCRE, "c", False))
                r.append(("texte", x - 3 * len(q) + 6, y - 7, q, 10, ENCRE, "w", False))
            elif q is None:
                r.append(("texte", x, y, a, 13, "#c0262d" if a == "?" else ENCRE, "c", False))
            else:
                r.append(("texte", x, y - 11, a, 12, ENCRE, "c", False))
                r.append(("texte", x, y + 11, q, 12, ENCRE, "c", False))
                w = max(len(a), len(q)) * 3.7
                r.append(("ligne", [(x - w, y), (x + w, y)], ENCRE, 1.1, False, False))
        n = b.get("nom") or ("" if t in ("som", "E", "S", "D") else BLOCS[t][1])
        if t == "C":
            n = (b.get("nom") + " : " if b.get("nom") else "") + sous_c
        if n:
            r.append(("texte", x, y + (-h / 2 - 9 if t in ("D", "sonde") else h / 2 + 9), n, 10,
                      ENCRE2, "c", False))
        if ports:
            e, s = ports_bloc(b, params, var)
            pris = {k["port"] for k in d["liens"] if k["vers"] == b["id"]}
            r += [("rond", p[0], p[1], 4, "white", "#257de0", 1.4) for k, p in e.items()
                  if k not in pris]
            if s:
                r.append(("rond", s[0], s[1], 4.5, "#257de0", "white", 1))
    return r


def _bornes(d, params="", var="p"):
    X, Y = [], []
    for b in d["blocs"]:
        l, h = taille_bloc(b, params, var)
        X += [b["x"] - l / 2 - 14, b["x"] + l / 2 + 14]
        Y += [b["y"] - h / 2 - 22, b["y"] + h / 2 + 22]
    for P in traces_liens(d, params, var):
        X += [p[0] for p in P]
        Y += [p[1] for p in P]
    return (min(X), min(Y), max(X), max(Y)) if X else (0, 0, 1, 1)


def trace_dessin(ax, an):
    """Rendu vectoriel du schéma dans des axes matplotlib (onglet Schéma, PDF, impression)."""
    from matplotlib.textpath import TextPath
    from matplotlib.patches import PathPatch, Polygon
    from matplotlib.transforms import Affine2D
    p = an.p
    d = p["dessin"]
    x0, y0, x1, y1 = _bornes(d, p["params"], p["var"])
    m = max(0.0, (620 - (x1 - x0)) / 2)     # évite d'agrandir démesurément un petit schéma
    ax.set_axis_off()
    ax.set_aspect("equal")
    ax.set_xlim(x0 - m, x1 + m)
    ax.set_ylim(y1, y0)
    ech = ax.get_position().width * ax.figure.get_figwidth() * 72 / (x1 - x0 + 2 * m)
    z = 0
    for q in primitives_schema(d, p["params"], p["var"], coupure=an.coupure,
                               sous_c="" if p["type"] == "Libre" else p["type"]):
        z += 1
        g, a = q[0], q[1:]
        if g == "rect":
            ax.add_patch(Rectangle(a[:2], a[2], a[3], fc=a[4], ec=a[5], lw=a[6] * ech, zorder=z))
        elif g == "rond":
            ax.add_patch(Circle(a[:2], a[2], fc=a[3], ec=a[4], lw=a[5] * ech, zorder=z))
        elif g == "ligne":
            P = a[0]
            ax.plot(*zip(*P), color=a[1], lw=a[2] * ech, zorder=z, solid_joinstyle="round")
            if a[3]:
                ax.add_patch(Polygon(_fleche(P), fc=a[1], ec="none", zorder=z))
        else:
            t = TextPath((0, 0), a[2], size=a[3])
            e = t.get_extents()
            dx = {"c": -(e.x0 + e.x1) / 2, "w": 0, "e": -e.x1}[a[5]]
            ax.add_patch(PathPatch(t, fc=a[4], ec=a[4], lw=0.5 * ech if a[6] else 0, zorder=z,
                                   transform=Affine2D().translate(dx, -a[3] * 0.36).scale(1, -1)
                                   .translate(a[0], a[1]) + ax.transData))


def _fleche(P, l=9.0, e=4.0):
    """Triangle de la pointe de flèche au bout d'un tracé."""
    (x1, y1), (x2, y2) = P[-2:]
    n = math.hypot(x2 - x1, y2 - y1) or 1
    u, v = (x2 - x1) / n, (y2 - y1) / n
    return [(x2, y2), (x2 - l * u - e * v, y2 - l * v + e * u), (x2 - l * u + e * v, y2 - l * v - e * u)]


def transforme(prims, z, ox, oy):
    """Passage des coordonnées de la feuille à celles de l'écran."""
    r = []
    for q in prims:
        g = q[0]
        if g == "rect":
            r.append((g, q[1] * z + ox, q[2] * z + oy, q[3] * z, q[4] * z, q[5], q[6], q[7]))
        elif g == "rond":
            r.append((g, q[1] * z + ox, q[2] * z + oy, q[3] * z) + q[4:])
        elif g == "ligne":
            r.append((g, [(x * z + ox, y * z + oy) for x, y in q[1]]) + q[2:])
        else:
            r.append((g, q[1] * z + ox, q[2] * z + oy, q[3], q[4] * z) + q[5:])
    return r


class Editeur:
    """Logique de l'éditeur. L'hôte graphique fournit :
    redessine(), modifie(), editer(bloc) -> bool, menu(liste de (texte, commande)),
    contexte() -> (paramètres, variable, type du correcteur), nouvelle_sonde(emplacement)."""

    PAL = 178               # largeur de la bibliothèque, en pixels
    AIDE = ("Glissez un bloc sur la feuille. Tirez depuis un rond bleu pour relier. Double-clic : "
            "réglages. R : retourner. Suppr : effacer. Clic droit : options.")

    def __init__(self, hote):
        self.h = hote
        self.d = dessin_vide()
        self.z, self.ox, self.oy = 1.0, self.PAL + 120, 220
        self.l, self.ht = 900, 600
        self.sel, self.sel_lien = set(), None
        self.act, self.souris = None, (0, 0)
        self.passe, self.futur, self.avant = [], [], None
        self.coupure, self.fautif, self.msg = None, None, ""
        self.dy_pal, self.cache = 0, (None, None)
        self.a_cadrer = True
        self.elements = []
        y, g = 8, None
        for t, b in BLOCS.items():
            if b[0] != g:
                g = b[0]
                self.elements.append((y, None, g))
                y += 22
            self.elements.append((y, t, b[1]))
            y += 27
        self.h_pal = y + 8

    # ---- accès -------------------------------------------------------------------
    def bloc(self, i):
        return next((b for b in self.d["blocs"] if b["id"] == i), None)

    def charge(self, d, garde_vue=False):
        self.d = json.loads(json.dumps(d))
        self.sel, self.sel_lien, self.act, self.msg = set(), None, None, ""
        if not garde_vue:
            self.passe, self.futur = [], []
            self.a_cadrer = True
        self.h.redessine()

    def traces(self):
        p, v, _ = self.h.contexte()
        cle = json.dumps([self.d["blocs"], self.d["liens"], p, v])
        if self.cache[0] != cle:
            self.cache = (cle, traces_liens(self.d, p, v))
        return self.cache[1]

    def monde(self, x, y):
        return (x - self.ox) / self.z, (y - self.oy) / self.z

    def dimension(self, l, h):
        self.l, self.ht = l, h
        self.dy_pal = min(0, max(self.dy_pal, h - self.h_pal))

    def cadrer(self):
        """Le cadrage est calculé à l'affichage, quand la taille de la feuille est connue."""
        self.a_cadrer = True
        self.h.redessine()

    def _cadre(self):
        self.a_cadrer = False
        if self.d["blocs"]:
            x0, y0, x1, y1 = _bornes(self.d, *self.h.contexte()[:2])
            L, H = self.l - self.PAL - 40, self.ht - 90
            self.z = max(0.3, min(1.5, L / (x1 - x0), H / (y1 - y0)))
            self.ox = self.PAL + 20 + (L - (x0 + x1) * self.z) / 2
            self.oy = 40 + (H - (y0 + y1) * self.z) / 2
        else:
            self.z, self.ox, self.oy = 1.0, self.PAL + 120, self.ht / 2

    # ---- historique ------------------------------------------------------------------
    def debut(self):
        self.avant = json.dumps(self.d)

    def fin(self):
        """À appeler après une modification : mémorise l'état précédent."""
        if self.avant is not None and self.avant != json.dumps(self.d):
            self.passe = self.passe[-99:] + [self.avant]
            self.futur = []
            self.avant = None
            self.h.modifie()
        self.avant = None
        self.h.redessine()

    def annuler(self, a="passe", b="futur"):
        if getattr(self, a):
            getattr(self, b).append(json.dumps(self.d))
            self.d = json.loads(getattr(self, a).pop())
            self.sel, self.sel_lien = set(), None
            self.h.modifie()
            self.h.redessine()

    def retablir(self):
        self.annuler("futur", "passe")

    # ---- modifications -----------------------------------------------------------------
    def ajoute(self, t, x, y):
        n = sum(1 for b in self.d["blocs"] if b["type"] == t)
        if n >= {"E": 1, "S": 1, "D": 1, "C": 1, "sonde": 3}.get(t, MAX_BLOCS) or \
                len(self.d["blocs"]) >= MAX_BLOCS:
            self.msg = "Le bloc « %s » est déjà sur la feuille (%d au maximum)." % (
                BLOCS[t][1], n) if len(self.d["blocs"]) < MAX_BLOCS else \
                "%d blocs au maximum." % MAX_BLOCS
            return None
        i = max([b["id"] for b in self.d["blocs"]] + [0]) + 1
        self.d["blocs"].append({"id": i, "type": t, "x": 10 * round(x / 10), "y": 10 * round(y / 10),
                                "params": params_bloc({"type": t, "params": {}}) if t == "som" else {},
                                "nom": self._nom_sonde() if t == "sonde" else "",
                                "inv": False})
        self.sel, self.sel_lien = {i}, None
        if t == "sonde":
            self.h.nouvelle_sonde(SONDES[n])
        return i

    def _nom_sonde(self):
        pris = {b["nom"] for b in self.d["blocs"]}
        return next(n for n in ("Sonde %d" % k for k in range(1, 9)) if n not in pris)

    def ajoute_auto(self, t):
        """Clic sur la bibliothèque : place le bloc à la suite du bloc sélectionné."""
        b = self.bloc(next(iter(self.sel))) if len(self.sel) == 1 else None
        if b and b["type"] not in SANS_SORTIE and t not in SANS_ENTREE:
            p, v, _ = self.h.contexte()
            sg = -1 if b.get("inv") else 1
            x = b["x"] + sg * (taille_bloc(b, p, v)[0] / 2 + 40 + taille_bloc(
                {"type": t, "params": {}}, p, v)[0] / 2)
            y = b["y"] + (90 if b["type"] == "D" else 0)
            while any(abs(q["x"] - x) < 60 and abs(q["y"] - y) < 50 for q in self.d["blocs"]):
                y += 80
            i = self.ajoute(t, x, y)
            if i:
                self.bloc(i)["inv"] = b.get("inv", False)
                self.relie(b["id"], i, None)
            return
        x, y = self.monde((self.PAL + self.l) / 2, self.ht / 2)
        while any(abs(q["x"] - x) < 60 and abs(q["y"] - y) < 50 for q in self.d["blocs"]):
            y += 70
        self.ajoute(t, x, y)

    def relie(self, de, vers, port):
        b, a = self.bloc(vers), self.bloc(de)
        if a["type"] in SANS_SORTIE or b["type"] in SANS_ENTREE:
            self.msg = "Une liaison va d'une sortie vers une entrée."
            return
        pris = {l["port"] for l in self.d["liens"] if l["vers"] == vers}
        if port is None:
            libres = [k for k in entrees_bloc(b) if k not in pris]
            if libres and b["type"] == "som" and "b" in libres and a["y"] > b["y"] + 20:
                port = "b"
            elif libres and b["type"] == "som" and "h" in libres and a["y"] < b["y"] - 20:
                port = "h"
            elif libres:
                port = libres[0]
            elif b["type"] == "som" and len(pris) < 3:
                port = next(k for k in "gbh" if k not in pris)
                b["params"] = dict(params_bloc(b), **{port: "+"})
            else:
                port = next(iter(entrees_bloc(b)))
        self.d["liens"] = [l for l in self.d["liens"] if (l["vers"], l["port"]) != (vers, port)]
        self.d["liens"].append({"de": de, "vers": vers, "port": port, "pli": None})

    def nettoie(self):
        """Retire les liens dont une extrémité n'existe plus."""
        P = {b["id"]: entrees_bloc(b) for b in self.d["blocs"]}
        self.d["liens"] = [l for l in self.d["liens"] if l["de"] in P and l["port"] in P.get(
            l["vers"], {})]
        c = self.d.get("coupure")
        if c and not any([l["vers"], l["port"]] == list(c) for l in self.d["liens"]):
            self.d["coupure"] = None

    def supprime(self):
        self.debut()
        if self.sel_lien is not None and self.sel_lien < len(self.d["liens"]):
            del self.d["liens"][self.sel_lien]
        self.d["blocs"] = [b for b in self.d["blocs"] if b["id"] not in self.sel]
        self.sel, self.sel_lien = set(), None
        self.nettoie()
        self.fin()

    def retourne(self):
        self.debut()
        for i in self.sel:
            b = self.bloc(i)
            if b["type"] != "D":
                b["inv"] = not b.get("inv")
        for l in self.d["liens"]:
            if l["de"] in self.sel or l["vers"] in self.sel:
                l["pli"] = None
        self.fin()

    def duplique(self):
        self.debut()
        nv = {}
        for i in sorted(self.sel):
            b = self.bloc(i)
            j = self.ajoute(b["type"], b["x"] + 30, b["y"] + 80)
            if j:
                nv[i] = j
                self.bloc(j).update(params=dict(b["params"]), nom=b["nom"], inv=b["inv"])
        for l in list(self.d["liens"]):
            if l["de"] in nv and l["vers"] in nv:
                self.d["liens"].append({"de": nv[l["de"]], "vers": nv[l["vers"]], "port": l["port"],
                                        "pli": None})
        self.sel = set(nv.values())
        self.fin()

    def edite(self, i):
        self.debut()
        if self.h.editer(self.bloc(i)):
            self.nettoie()
            self.fin()

    def remplace(self, d):
        self.debut()
        self.d = json.loads(json.dumps(d))
        self.sel, self.sel_lien = set(), None
        self.fin()
        self.cadrer()

    # ---- recherche sous la souris -----------------------------------------------------------
    def port_sous(self, x, y, genre):
        p, v, _ = self.h.contexte()
        r = 11 / min(self.z, 1.2)
        for b in reversed(self.d["blocs"]):
            e, s = ports_bloc(b, p, v)
            if genre == "sortie":
                if s and math.hypot(s[0] - x, s[1] - y) < r:
                    return b["id"], None
            else:
                for k, q in e.items():
                    if math.hypot(q[0] - x, q[1] - y) < r:
                        return b["id"], k
        return None

    def bloc_sous(self, x, y):
        p, v, _ = self.h.contexte()
        for b in reversed(self.d["blocs"]):
            l, h = taille_bloc(b, p, v)
            if abs(x - b["x"]) <= l / 2 + 2 and abs(y - b["y"]) <= h / 2 + 2:
                return b["id"]
        return None

    def lien_sous(self, x, y):
        """(indice du lien, indice du segment) le plus proche."""
        m = (6 / self.z, None)
        for i, P in enumerate(self.traces()):
            for j, ((a, b), (c, d)) in enumerate(zip(P[:-1], P[1:])):
                q = math.hypot(x - min(max(x, min(a, c)), max(a, c)),
                               y - min(max(y, min(b, d)), max(b, d)))
                if q < m[0]:
                    m = (q, (i, j))
        return m[1]

    # ---- souris et clavier --------------------------------------------------------------------
    def presse(self, sx, sy, maj=False, droit=False):
        self.souris, self.msg = (sx, sy), ""
        if sx < self.PAL:
            for y, t, _ in self.elements:
                if t and y <= sy - self.dy_pal < y + 26 and not droit:
                    self.act = ("nouveau", t)
            return self.h.redessine()
        x, y = self.monde(sx, sy)
        if droit:
            return self.menu(x, y)
        s, e = self.port_sous(x, y, "sortie"), self.port_sous(x, y, "entree")
        if s:
            self.act = ("lien", s[0], None)
        elif e and not any((l["vers"], l["port"]) == e for l in self.d["liens"]):
            self.act = ("lien_inv",) + e
        else:
            i = self.bloc_sous(x, y)
            q = None if i is not None else self.lien_sous(x, y)
            if i is not None:
                if maj:
                    self.sel ^= {i}
                elif i not in self.sel:
                    self.sel = {i}
                self.sel_lien = None
                self.debut()
                self.act = ("deplace", x, y, {j: (self.bloc(j)["x"], self.bloc(j)["y"])
                                              for j in self.sel})
            elif q:
                self.sel, self.sel_lien = set(), q[0]
                P = self.traces()[q[0]]
                a, b = P[q[1]], P[q[1] + 1]
                self.debut()
                self.act = ("pli", q[0], "x" if abs(a[0] - b[0]) < 0.01 else "y", sx, sy)
            elif maj:
                self.act = ("cadre", x, y)
            else:
                self.act = ("vue", sx, sy, self.ox, self.oy, False)
        self.h.redessine()

    def bouge(self, sx, sy):
        self.souris = (sx, sy)
        if not self.act:
            return
        x, y = self.monde(sx, sy)
        g = self.act[0]
        if g == "deplace":
            _, x0, y0, pos = self.act
            dx, dy = 10 * round((x - x0) / 10), 10 * round((y - y0) / 10)
            for i, (a, b) in pos.items():
                self.bloc(i).update(x=a + dx, y=b + dy)
        elif g == "vue":
            _, a, b, ox, oy, _ = self.act
            if abs(sx - a) + abs(sy - b) > 3 or self.act[5]:
                self.act = self.act[:5] + (True,)
                self.ox, self.oy = ox + sx - a, oy + sy - b
        elif g == "pli" and (abs(sx - self.act[3]) + abs(sy - self.act[4]) > 4 or
                             self.d["liens"][self.act[1]]["pli"]):
            self.d["liens"][self.act[1]]["pli"] = [
                self.act[2], 10 * round((x if self.act[2] == "x" else y) / 10)]
        self.h.redessine()

    def relache(self, sx, sy):
        a, self.act = self.act, None
        if not a:
            return
        x, y = self.monde(sx, sy)
        if a[0] == "nouveau":
            self.debut()
            if sx < self.PAL:
                self.ajoute_auto(a[1])
            else:
                self.ajoute(a[1], x, y)
            return self.fin()
        if a[0] == "lien":
            self.debut()
            q = self.port_sous(x, y, "entree")
            i = self.bloc_sous(x, y)
            if q:
                self.relie(a[1], *q)
            elif i is not None and i != a[1]:
                self.relie(a[1], i, None)
            return self.fin()
        if a[0] == "lien_inv":
            self.debut()
            q = self.port_sous(x, y, "sortie")
            i = q[0] if q else self.bloc_sous(x, y)
            if i is None:
                l = self.lien_sous(x, y)
                i = self.d["liens"][l[0]]["de"] if l else None
            if i is not None and (q or i != a[1]):
                self.relie(i, a[1], a[2])
            return self.fin()
        if a[0] in ("deplace", "pli"):
            return self.fin()
        if a[0] == "cadre":
            x0, x1, y0, y1 = min(x, a[1]), max(x, a[1]), min(y, a[2]), max(y, a[2])
            self.sel = {b["id"] for b in self.d["blocs"] if x0 <= b["x"] <= x1 and y0 <= b["y"] <= y1}
        elif a[0] == "vue" and not a[5]:
            self.sel, self.sel_lien = set(), None
        self.h.redessine()

    def double(self, sx, sy):
        if sx < self.PAL:
            return self.presse(sx, sy)
        self.act = None
        x, y = self.monde(sx, sy)
        i = self.bloc_sous(x, y)
        if i is not None:
            self.sel = {i}
            return self.edite(i)
        q = self.lien_sous(x, y)
        if q:
            self.debut()
            self.d["liens"][q[0]]["pli"] = None
            self.fin()

    def roulette(self, sx, sy, sens):
        """sens > 0 : vers l'avant."""
        if sx < self.PAL:
            self.dy_pal = min(0, max(self.dy_pal + 40 * sens, self.ht - self.h_pal))
        else:
            z = max(0.25, min(3, self.z * (1.12 if sens > 0 else 1 / 1.12)))
            self.ox, self.oy = sx - (sx - self.ox) * z / self.z, sy - (sy - self.oy) * z / self.z
            self.z = z
        self.h.redessine()

    def touche(self, nom, ctrl=False):
        """Renvoie True si la touche est utilisée par l'éditeur."""
        f = {("delete", False): self.supprime, ("backspace", False): self.supprime,
             ("r", False): self.retourne, ("f", False): self.cadrer, ("z", True): self.annuler,
             ("y", True): self.retablir, ("d", True): self.duplique}.get((nom.lower(), ctrl))
        d = {"left": (-10, 0), "right": (10, 0), "up": (0, -10), "down": (0, 10)}.get(nom.lower())
        if f:
            f()
        elif nom.lower() == "return" and len(self.sel) == 1:
            self.edite(next(iter(self.sel)))
        elif (nom.lower(), ctrl) == ("a", True):
            self.sel = {b["id"] for b in self.d["blocs"]}
        elif nom.lower() == "escape":
            self.act, self.sel, self.sel_lien = None, set(), None
        elif d and self.sel:
            self.debut()
            for i in self.sel:
                b = self.bloc(i)
                b.update(x=b["x"] + d[0], y=b["y"] + d[1])
            self.fin()
        else:
            return False
        self.h.redessine()
        return True

    def menu(self, x, y):
        i = self.bloc_sous(x, y)
        q = None if i is not None else self.lien_sous(x, y)
        if i is not None:
            if i not in self.sel:
                self.sel = {i}
            self.sel_lien = None
            m = [("Réglages...", lambda: self.edite(i)), ("Retourner (R)", self.retourne),
                 ("Dupliquer (Ctrl+D)", self.duplique), ("Supprimer (Suppr)", self.supprime)]
        elif q:
            self.sel, self.sel_lien = set(), q[0]
            l = self.d["liens"][q[0]]

            def coupe(v):
                self.debut()
                self.d["coupure"] = v
                self.fin()

            def auto():
                self.debut()
                l["pli"] = None
                self.fin()
            m = [("Ouvrir la boucle ici (définit la BO)", lambda: coupe([l["vers"], l["port"]])),
                 ("Point d'ouverture automatique", lambda: coupe(None)),
                 ("Tracé automatique", auto), ("Supprimer (Suppr)", self.supprime)]
        else:
            m = [("Tout afficher (F)", self.cadrer), ("Annuler (Ctrl+Z)", self.annuler),
                 ("Rétablir (Ctrl+Y)", self.retablir)]
        self.h.redessine()
        self.h.menu(m)

    # ---- affichage ------------------------------------------------------------------------------
    def primitives(self):
        if self.a_cadrer:
            self._cadre()
        p, v, tc = self.h.contexte()
        z, r = self.z, [("rect", 0, 0, self.l, self.ht, "white", "white", 0)]
        pas = 40 * z if z > 0.45 else 80 * z
        n0 = math.ceil((self.PAL - self.ox) / pas)
        for i in range(n0, n0 + int((self.l - self.PAL) / pas) + 1):
            r.append(("ligne", [(self.ox + i * pas, 0), (self.ox + i * pas, self.ht)], "#f0f0f0", 1,
                      False, False))
        for i in range(math.ceil(-self.oy / pas), int((self.ht - self.oy) / pas) + 1):
            r.append(("ligne", [(self.PAL, self.oy + i * pas), (self.l, self.oy + i * pas)],
                      "#f0f0f0", 1, False, False))
        r += transforme(primitives_schema(self.d, p, v, self.sel, self.sel_lien, self.coupure,
                                          self.fautif, True, tc, self.traces()), z, self.ox, self.oy)
        x, y = self.monde(*self.souris)
        a = self.act
        if a and a[0] in ("lien", "lien_inv"):
            e, s = ports_bloc(self.bloc(a[1]), p, v)
            q = s if a[0] == "lien" else e[a[2]]
            r += transforme([("ligne", [q[:2], (x, y)], "#257de0", 2, a[0] == "lien", True)], z,
                            self.ox, self.oy)
        elif a and a[0] == "cadre":
            r += transforme([("ligne", [(a[1], a[2]), (x, a[2]), (x, y), (a[1], y), (a[1], a[2])],
                              "#257de0", 1, False, True)], z, self.ox, self.oy)
        if not self.d["blocs"]:
            r.append(("texte", (self.PAL + self.l) / 2, self.ht / 2 - 14,
                      "Glissez ici des blocs de la bibliothèque", 15, ENCRE2, "c", True))
            r.append(("texte", (self.PAL + self.l) / 2, self.ht / 2 + 12,
                      "ou partez de la boucle standard avec le bouton ci-dessus", 12, ENCRE2, "c",
                      False))
        # Bibliothèque
        r.append(("rect", 0, 0, self.PAL, self.ht, "#f6f6f4", "#d8d8d8", 1))
        for y0, t, nom in self.elements:
            yy = y0 + self.dy_pal
            if yy > self.ht or yy < -27:
                continue
            if t is None:
                r.append(("texte", 8, yy + 12, nom, 11, COULEUR_GROUPE[nom], "w", True))
                continue
            sur = 0 <= self.souris[0] < self.PAL and yy <= self.souris[1] < yy + 26
            r.append(("rect", 6, yy, self.PAL - 12, 25, "#dcebfb" if sur else "white", "#dddddd", 1))
            r.append(("rect", 6, yy, 4, 25, COULEUR_GROUPE[BLOCS[t][0]],
                      COULEUR_GROUPE[BLOCS[t][0]], 0))
            r.append(("texte", 17, yy + 12.5, nom, 11, ENCRE, "w", False))
        if a and a[0] == "nouveau" and self.souris[0] >= self.PAL:
            l, h = (q * z for q in taille_bloc({"type": a[1], "params": {}}, p, v))
            sx, sy = self.souris
            r.append(("rect", sx - l / 2, sy - h / 2, l, h, "#eef5fd", "#257de0", 1.4))
            r.append(("texte", sx, sy, BLOCS[a[1]][2], 12 * z, ENCRE, "c", False))
        r.append(("rect", self.PAL, self.ht - 24, self.l - self.PAL, 24, "#f6f6f4", "#d8d8d8", 1))
        r.append(("texte", self.PAL + 8, self.ht - 12, self.msg or self.AIDE, 10.5,
                  "#b3202a" if self.msg else ENCRE2, "w", False))
        return r


# ============================================================================
#  11. INTERFACE TKINTER
# ============================================================================

import shutil
import subprocess
import tkinter as tk
from tkinter import filedialog, font as tkfont, messagebox, ttk

from matplotlib.backends.backend_tkagg import FigureCanvasTkAgg, NavigationToolbar2Tk


class BarreOutils(NavigationToolbar2Tk):
    toolitems = BARRE_OUTILS


def ouvrir_fichier(chemin):
    """Ouvre un fichier avec l'application associée."""
    if sys.platform.startswith("win"):
        os.startfile(chemin)
    else:
        subprocess.Popen(["open" if sys.platform == "darwin" else "xdg-open", chemin],
                         stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)


class FeuilleTk(tk.Canvas):
    """Feuille de dessin tkinter : affiche les primitives et relaie la souris à l'éditeur."""

    def __init__(self, parent, app):
        super().__init__(parent, bg="white", highlightthickness=0, takefocus=True)
        self.app, self.attente = app, None
        self.ed = Editeur(self)
        self.bind("<Configure>", lambda e: (self.ed.dimension(e.width, e.height), self.redessine()))
        self.bind("<Map>", lambda e: self.redessine())
        self.bind("<Button-1>", lambda e: (self.focus_set(), self.ed.presse(
            e.x, e.y, bool(e.state & 1))))
        self.bind("<B1-Motion>", lambda e: self.ed.bouge(e.x, e.y))
        self.bind("<Motion>", self._survol)
        self.bind("<ButtonRelease-1>", lambda e: self.ed.relache(e.x, e.y))
        self.bind("<Double-Button-1>", lambda e: self.ed.double(e.x, e.y))
        droit = "<Button-2>" if sys.platform == "darwin" else "<Button-3>"
        self.bind(droit, self._droit)
        for s in ("<MouseWheel>", "<Button-4>", "<Button-5>"):
            self.bind(s, lambda e: self.ed.roulette(e.x, e.y, 1 if e.num == 4 or e.delta > 0 else -1))
        self.bind("<Key>", self._touche)

    def _survol(self, e):
        avant = self.ed.souris[0] < self.ed.PAL
        self.ed.bouge(e.x, e.y)
        if avant or e.x < self.ed.PAL:
            self.redessine()

    def _droit(self, e):
        self.focus_set()
        self.pos = e.x_root, e.y_root
        self.ed.presse(e.x, e.y, droit=True)

    def _touche(self, e):
        ctrl = bool(e.state & (0xC if sys.platform == "darwin" else 4))
        if self.ed.touche(e.keysym, ctrl):
            return "break"

    # ---- services demandés par l'éditeur
    def redessine(self):
        if self.attente is None:
            self.attente = self.after_idle(self._dessine)

    def _dessine(self):
        self.attente = None
        if not self.winfo_ismapped():
            return
        self.delete("all")
        for q in self.ed.primitives():
            g, a = q[0], q[1:]
            if g == "rect":
                self.create_rectangle(a[0], a[1], a[0] + a[2], a[1] + a[3], fill=a[4],
                                      outline=a[5] if a[6] else "", width=a[6])
            elif g == "rond":
                x, y, t = a[:3]
                self.create_oval(x - t, y - t, x + t, y + t, fill=a[3], outline=a[4], width=a[5])
            elif g == "ligne":
                if len(a[0]) > 1:
                    self.create_line([c for p in a[0] for c in p], fill=a[1], width=a[2],
                                     arrow="last" if a[3] else "none", arrowshape=(9, 10, 4),
                                     dash=(5, 3) if a[4] else ())
            else:
                self.create_text(a[0], a[1], text=a[2], fill=a[4], anchor={
                    "c": "center", "w": "w", "e": "e"}[a[5]], font=(
                        self.app.famille, -max(6, round(a[3])), "bold" if a[6] else "normal"))

    def modifie(self):
        self.app.dessin_modifie()

    def contexte(self):
        return self.app.v["params"].get(), self.app.v["var"].get(), self.app.v["type"].get()

    def nouvelle_sonde(self, emplacement):
        self.app.vvoir[emplacement].set(True)

    def menu(self, items):
        m = tk.Menu(self, tearoff=0)
        for n, cmd in items:
            m.add_command(label=n, command=cmd)
        m.tk_popup(*self.pos)

    def editer(self, b):
        return self.app.editer_bloc(b)


class Application(tk.Tk):
    def __init__(self, fichier=None):
        super().__init__()
        self.withdraw()
        # Icône de la fenêtre (remplace la plume de Tk), y compris pour les dialogues
        self.icones = [tk.PhotoImage(data=ICONES[n]) for n in (256, 64, 32, 16)]
        self.iconphoto(True, *self.icones)
        self.geometry("%dx%d" % (min(1320, self.winfo_screenwidth() - 60),
                                 min(830, self.winfo_screenheight() - 100)))
        self.minsize(900, 560)
        self.fichier, self.minuterie, self.charge = None, None, False
        self.an, self.a_tracer, self.base_K = None, set(), None
        self.projet = projet_neuf()
        self._style()
        self._variables()
        self._menus()
        self._interface()
        self.protocol("WM_DELETE_WINDOW", self.quitter)
        self.vers_interface(self.projet)
        self.sauve = self.vers_projet()
        if fichier:
            self.ouvrir(fichier)
        self.titre()
        self.deiconify()

    def report_callback_exception(self, typ, val, tb):
        if issubclass(typ, (ErreurSaisie, OSError)):
            messagebox.showerror(APP_NOM, str(val), parent=self)
        else:
            import traceback
            traceback.print_exception(typ, val, tb)
            messagebox.showerror(APP_NOM, "Erreur inattendue : %s" % val, parent=self)

    # ---- construction ----------------------------------------------------------
    def _style(self):
        st = ttk.Style(self)
        if st.theme_use() == "default":
            st.theme_use("clam")
        fond = st.lookup("TFrame", "background") or "#f0f0f0"
        self.configure(background=fond)
        self.famille = tkfont.nametofont("TkDefaultFont").actual("family")
        self.fond = fond
        st.configure("Titre.TLabel", font=(self.famille, 10, "bold"))
        st.configure("Aide.TLabel", foreground="#666666")

    def _variables(self):
        self.v = {}
        for k, x in projet_neuf().items():
            if isinstance(x, bool):
                self.v[k] = tk.BooleanVar(self)
            elif isinstance(x, str) and k != "notes":
                self.v[k] = tk.StringVar(self)
        self.v["pade"] = tk.IntVar(self)
        self.vvoir = {k: tk.BooleanVar(self) for k in SYSTEMES}
        self.vcorr = {}
        for v in list(self.v.values()) + list(self.vvoir.values()):
            v.trace_add("write", lambda *a: self.planifie())
        self.v["type"].trace_add("write", lambda *a: self.champs_correcteur())

    def _menus(self):
        barre = tk.Menu(self)
        m = tk.Menu(barre, tearoff=0)
        touche = "Command" if sys.platform == "darwin" else "Control"
        nom = "Cmd" if sys.platform == "darwin" else "Ctrl"

        def item(menu, texte, cmd, t=None, maj=False):
            menu.add_command(label=texte, command=cmd, accelerator="%s+%s%s" % (
                nom, "Maj+" if maj else "", t.upper()) if t else "")
            if t:
                self.bind_all("<%s-%s>" % (touche, t.upper() if maj else t),
                              lambda e: (cmd(), "break")[1])

        item(m, "Nouveau", self.nouveau, "n")
        item(m, "Ouvrir...", self.ouvrir, "o")
        self.m_recents = tk.Menu(m, tearoff=0, postcommand=self.maj_recents)
        m.add_cascade(label="Fichiers récents", menu=self.m_recents)
        m.add_separator()
        item(m, "Enregistrer", self.enregistrer, "s")
        item(m, "Enregistrer sous...", self.enregistrer_sous, "s", True)
        m.add_separator()
        item(m, "Importer des mesures (CSV)...", self.importer)
        item(m, "Retirer les mesures", self.retirer_mesures)
        m.add_separator()
        item(m, "Exporter en PDF...", self.exporter, "e")
        item(m, "Exporter les réponses temporelles (CSV)...", lambda: self.exporter_donnees("temps"))
        item(m, "Exporter les réponses fréquentielles (CSV)...",
             lambda: self.exporter_donnees("freq"))
        item(m, "Imprimer...", self.imprimer, "p")
        m.add_separator()
        item(m, "Quitter", self.quitter, "q")
        barre.add_cascade(label="Fichier", menu=m)
        m = tk.Menu(barre, tearoff=0)
        for k in EXEMPLES:
            m.add_command(label=k, command=lambda k=k: self.exemple(k))
        barre.add_cascade(label="Exemples", menu=m)
        m = tk.Menu(barre, tearoff=0)
        item(m, "Assistant de réglage...", self.assistant, "r")
        m.add_separator()
        item(m, "Mémoriser le réglage actuel...", self.memoriser, "m")
        item(m, "Effacer les réglages mémorisés", self.effacer_refs)
        barre.add_cascade(label="Outils", menu=m)
        m = tk.Menu(barre, tearoff=0)
        m.add_checkbutton(label="Diagrammes asymptotiques (Bode)", variable=self.v["asymptotes"])
        m.add_checkbutton(label="Repères (marges, tr5%, dépassement)", variable=self.v["reperes"])
        m.add_checkbutton(label="Fréquences en Hz", variable=self.v["hz"])
        m.add_separator()
        for s in "ps":
            m.add_radiobutton(label="Variable de Laplace : %s" % s, value=s, variable=self.v["var"])
        s = tk.Menu(m, tearoff=0)
        for i in range(1, 9):
            s.add_radiobutton(label=str(i), value=i, variable=self.v["pade"])
        m.add_cascade(label="Ordre de Padé (retard pur)", menu=s)
        barre.add_cascade(label="Affichage", menu=m)
        m = tk.Menu(barre, tearoff=0)
        m.add_command(label="Mode d'emploi", command=self.aide, accelerator="F1")
        barre.add_cascade(label="Aide", menu=m)
        self.bind_class("Text", "<Control-o>", "")   # sinon Ctrl+O insère une ligne dans les notes
        self.bind_all("<F1>", lambda e: self.aide())
        m = tk.Menu(barre, tearoff=0)
        m.add_command(label=A_PROPOS, command=self.a_propos)
        barre.add_cascade(label="À propos", menu=m)
        self.config(menu=barre)

    def _interface(self):
        bas = ttk.Frame(self, padding=(8, 4))
        bas.pack(side="bottom", fill="x")
        self.etat = tk.Label(bas, anchor="w", bg=self.fond, font=(self.famille, 10, "bold"))
        self.etat.pack(side="left", fill="x", expand=True)
        pan = ttk.PanedWindow(self, orient="horizontal")
        pan.pack(fill="both", expand=True)
        cadre = ttk.Frame(pan)
        pan.add(cadre, weight=0)
        c = tk.Canvas(cadre, width=330, highlightthickness=0, bg=self.fond)
        asc = ttk.Scrollbar(cadre, command=c.yview)
        c.configure(yscrollcommand=asc.set)
        asc.pack(side="right", fill="y")
        c.pack(side="left", fill="both", expand=True)
        g = ttk.Frame(c, padding=8)
        idw = c.create_window(0, 0, window=g, anchor="nw")
        g.bind("<Configure>", lambda e: c.configure(scrollregion=c.bbox("all")))
        c.bind("<Configure>", lambda e: c.itemconfigure(idw, width=e.width))

        def molette(e):
            w = self.winfo_containing(e.x_root, e.y_root)
            if w is None or not str(w).startswith(str(cadre)) or g.winfo_height() <= c.winfo_height():
                return
            c.yview_scroll(-1 if e.num == 4 or e.delta > 0 else 1, "units")
        for s in ("<MouseWheel>", "<Button-4>", "<Button-5>"):
            self.bind_all(s, molette, add="+")
        self._saisies(g)

        self.onglets = ttk.Notebook(pan)
        pan.add(self.onglets, weight=1)
        f = ttk.Frame(self.onglets)
        self.onglets.add(f, text="Éditeur")
        b = ttk.Frame(f, padding=4)
        b.pack(fill="x")
        self.feuille = FeuilleTk(f, self)
        self.feuille.pack(fill="both", expand=True)
        self.ed = ed = self.feuille.ed
        for n, cmd in (("Reprendre la boucle standard", self.reprendre_standard),
                       ("Annuler", ed.annuler), ("Rétablir", ed.retablir),
                       ("Retourner", ed.retourne), ("Supprimer", ed.supprime),
                       ("Tout afficher", ed.cadrer), ("Tout effacer", self.effacer_schema)):
            ttk.Button(b, text=n, command=cmd).pack(side="left", padx=(0, 4))
        self.vues = {}
        for cle, nom in ONGLETS:
            f = ttk.Frame(self.onglets)
            self.onglets.add(f, text=nom)
            if cle == "temps":
                self.f_courbes = ttk.Frame(f, padding=(8, 4))
                self.f_courbes.pack(side="top", fill="x")
                self.courbes, self.v_courbes = None, {}
            fig = Figure(figsize=(7, 5), dpi=100, facecolor="white")
            can = FigureCanvasTkAgg(fig, f)
            b = BarreOutils(can, f, pack_toolbar=False)
            b.pack(side="bottom", fill="x")
            can.get_tk_widget().pack(fill="both", expand=True)
            cur = Curseur(can, lambda b=b: not b.mode)
            self.vues[cle] = (fig, can, b, cur)
        f = ttk.Frame(self.onglets)
        self.onglets.add(f, text="Résultats")
        self.resultats = self._texte(f)
        f = ttk.Frame(self.onglets, padding=6)
        self.onglets.add(f, text="Notes")
        h = ttk.Frame(f)
        h.pack(fill="x", pady=(0, 6))
        for k, n, w in (("titre", "Titre", 34), ("auteur", "Auteur", 22), ("date", "Date", 12)):
            ttk.Label(h, text=n).pack(side="left", padx=(0, 4))
            ttk.Entry(h, textvariable=self.v[k], width=w).pack(side="left", padx=(0, 12))
        self.notes = tk.Text(f, wrap="word", undo=True, font=(self.famille, 11), padx=8, pady=8)
        self.notes.pack(fill="both", expand=True)
        self.notes.bind("<<Modified>>", self._notes_modifiees)
        self.cles_onglets = ["editeur"] + [k for k, _ in ONGLETS] + ["resultats", "notes"]
        self.montre("temps")
        self.onglets.bind("<<NotebookTabChanged>>", lambda e: self.trace_visible())

    def montre(self, cle):
        self.onglets.select(self.cles_onglets.index(cle))

    def _texte(self, parent):
        t = tk.Text(parent, wrap="word", padx=14, pady=10, bg="white", fg=ENCRE,
                    font=(self.famille, 10), state="disabled", relief="flat")
        s = ttk.Scrollbar(parent, command=t.yview)
        t.configure(yscrollcommand=s.set)
        s.pack(side="right", fill="y")
        t.pack(fill="both", expand=True)
        t.tag_configure("h", font=(self.famille, 12, "bold"), spacing1=14, spacing3=4)
        t.tag_configure("th", foreground=ENCRE2)
        t.tag_configure("p", spacing3=3)
        t.tag_configure("ok", foreground="#006c10", font=(self.famille, 11, "bold"))
        t.tag_configure("bad", foreground="#b3202a", font=(self.famille, 11, "bold"))
        return t

    def remplir(self, t, blocs):
        police = tkfont.Font(self, (self.famille, 10))
        t.configure(state="normal")
        t.delete("1.0", "end")
        for i, (genre, c) in enumerate(blocs):
            if genre == "t":
                # Colonnes alignées par des taquets de tabulation propres à chaque tableau
                x, taquets = 12, [12]
                for q in range(len(c[0]) - 1):
                    x += max(police.measure(l[q]) for l in c) + 28
                    taquets.append(x)
                tag = "tab%d" % i
                t.tag_configure(tag, tabs=taquets)
                for j, l in enumerate(c):
                    t.insert("end", "\t" + "\t".join(l) + "\n", ("th", tag) if j == 0 else tag)
            else:
                t.insert("end", ("✔ " if genre == "ok" else "✘ " if genre == "bad" else "")
                         + c + "\n", genre)
        t.configure(state="disabled")

    def _saisies(self, g):
        g.columnconfigure(1, weight=1)
        self.ligne = 0

        def titre(s):
            ttk.Label(g, text=s, style="Titre.TLabel").grid(
                row=self.ligne, column=0, columnspan=2, sticky="w", pady=(10 if self.ligne else 0, 3))
            self.ligne += 1

        def champ(nom, cle, parent=g):
            ttk.Label(g, text=nom).grid(row=self.ligne, column=0, sticky="w", padx=(0, 6), pady=2)
            e = ttk.Entry(g, textvariable=self.v[cle])
            e.grid(row=self.ligne, column=1, sticky="ew", pady=2)
            self.ligne += 1
            return e

        titre("Structure étudiée")
        for k, n in STRUCTURES.items():
            ttk.Radiobutton(g, text=n, value=k, variable=self.v["mode"]).grid(
                row=self.ligne, column=0, columnspan=2, sticky="w")
            self.ligne += 1
        titre("Système")
        self.e_std = [champ("Procédé G(p)", "G"), champ("Retard pur (s)", "retard"),
                      champ("Retour H(p)", "H")]
        champ("Paramètres", "params")
        ttk.Label(g, text="ex. : Km=2; T=0.1", style="Aide.TLabel").grid(
            row=self.ligne, column=1, sticky="w")
        self.ligne += 1

        titre("Correcteur")
        ttk.Label(g, text="Type").grid(row=self.ligne, column=0, sticky="w")
        ttk.Combobox(g, textvariable=self.v["type"], values=list(CORRECTEURS), state="readonly"
                     ).grid(row=self.ligne, column=1, sticky="ew", pady=2)
        self.ligne += 1
        self.formule = ttk.Label(g, style="Aide.TLabel", wraplength=310)
        self.formule.grid(row=self.ligne, column=0, columnspan=2, sticky="w")
        self.ligne += 1
        champ("Gain K", "K")
        self.curseur = ttk.Scale(g, from_=-1, to=1, command=self.curseur_K)
        self.curseur.grid(row=self.ligne, column=0, columnspan=2, sticky="ew", pady=2)
        self.curseur.bind("<ButtonRelease-1>", self.relache_K)
        self.ligne += 1
        self.f_corr = ttk.Frame(g)
        self.f_corr.columnconfigure(1, weight=1)
        self.f_corr.grid(row=self.ligne, column=0, columnspan=2, sticky="ew")
        self.ligne += 1
        f = ttk.Frame(g)
        f.grid(row=self.ligne, column=0, columnspan=2, sticky="ew", pady=(4, 0))
        ttk.Button(f, text="Assistant...", command=self.assistant).pack(side="left", padx=(0, 6))
        ttk.Button(f, text="Mémoriser...", command=self.memoriser).pack(side="left")
        self.ligne += 1

        titre("Systèmes à tracer (temporel et Bode)")
        self.c_voir = {}
        for k, (_, desc, coul) in SYSTEMES.items():
            f = ttk.Frame(g)
            f.grid(row=self.ligne, column=0, columnspan=2, sticky="w")
            tk.Frame(f, width=14, height=4, bg=coul).pack(side="left", padx=(0, 6))
            self.c_voir[k] = ttk.Checkbutton(f, text=desc, variable=self.vvoir[k])
            self.c_voir[k].pack(side="left")
            self.ligne += 1

        titre("Entrée")
        ttk.Label(g, text="Signal e(t)").grid(row=self.ligne, column=0, sticky="w")
        ttk.Combobox(g, textvariable=self.v["signal"], values=SIGNAUX, state="readonly").grid(
            row=self.ligne, column=1, sticky="ew", pady=2)
        self.ligne += 1
        champ("Amplitude", "amp")
        self.e_omega = champ("Pulsation (rad/s)", "omega")
        ttk.Checkbutton(g, text="Échelon de perturbation D", variable=self.v["pert"]).grid(
            row=self.ligne, column=0, columnspan=2, sticky="w")
        self.ligne += 1
        self.e_pa = champ("Amplitude de D", "pert_amp")
        self.e_pt = champ("Instant (s)", "pert_t")

        titre("Échelles (vide = automatique)")
        champ("Durée (s)", "tmax")
        champ("ω min (rad/s)", "wmin")
        champ("ω max (rad/s)", "wmax")

    def champs_correcteur(self):
        for w in self.f_corr.winfo_children():
            w.destroy()
        t = self.v["type"].get()
        self.formule.configure(text=FORMULES.get(t, ""))
        for i, (c, lab, d) in enumerate(CORRECTEURS.get(t, [])):
            if c not in self.vcorr:
                self.vcorr[c] = tk.StringVar(self, d)
                self.vcorr[c].trace_add("write", lambda *a: self.planifie())
            ttk.Label(self.f_corr, text=lab).grid(row=i, column=0, sticky="w", padx=(0, 6), pady=2)
            ttk.Entry(self.f_corr, textvariable=self.vcorr[c]).grid(row=i, column=1, sticky="ew")

    # ---- projet <-> interface ----------------------------------------------------
    def vers_projet(self):
        p = dict(self.projet)
        for k, v in self.v.items():
            p[k] = v.get()
        p["voir"] = [k for k, v in self.vvoir.items() if v.get()]
        p["corr"] = {c: self.vcorr[c].get() for c, _, _ in CORRECTEURS[p["type"]]}
        p["notes"] = self.notes.get("1.0", "end-1c")
        p["dessin"] = json.loads(json.dumps(self.ed.d))
        return p

    def vers_interface(self, p):
        self.charge = True
        self.projet = dict(p)
        for c, lab, d in [x for l in CORRECTEURS.values() for x in l]:
            if c in self.vcorr:
                self.vcorr[c].set(p["corr"].get(c, d))
        for k, v in self.v.items():
            v.set(p[k])
        for c, x in p["corr"].items():
            if c in self.vcorr:
                self.vcorr[c].set(x)
        for k, v in self.vvoir.items():
            v.set(k in p["voir"])
        self.notes.delete("1.0", "end")
        self.notes.insert("1.0", p["notes"])
        self.notes.edit_modified(False)
        self.curseur.set(0)
        if self.ed.d != p["dessin"]:
            self.ed.charge(p["dessin"])
        self.charge = False
        self.recalcule()

    def _notes_modifiees(self, e):
        if self.notes.edit_modified():
            self.notes.edit_modified(False)
            self.planifie()

    def planifie(self, delai=350):
        if self.charge:
            return
        if self.minuterie:
            self.after_cancel(self.minuterie)
        self.minuterie = self.after(delai, self.recalcule)

    def recalcule(self):
        if self.minuterie:
            self.after_cancel(self.minuterie)
            self.minuterie = None
        # Un système que l'on vient de cocher à gauche redevient visible dans l'onglet Temporel
        avant = self.projet["voir"]
        self.projet = self.vers_projet()
        self.projet["caches"] = [k for k in self.projet["caches"] if k in avant or
                                 k not in self.projet["voir"]]
        s = self.projet["signal"] in ("Sinus", "Carré")
        self.e_omega.configure(state="normal" if s else "disabled")
        for e in (self.e_pa, self.e_pt):
            e.configure(state="normal" if self.projet["pert"] else "disabled")
        libre = self.projet["mode"] == "dessin"
        for e in self.e_std:
            e.configure(state="disabled" if libre else "normal")
        self.titre()
        self.ed.fautif = self.ed.coupure = None
        self.feuille.redessine()
        try:
            self.an = Analyse(self.projet)
        except ErreurSaisie as e:
            self.ed.fautif = getattr(e, "bloc", None)
            self.etat.configure(text="⚠ " + str(e), fg="#b3202a")
            return False
        self.etat.configure(text=self.an.resume(),
                            fg="#006c10" if self.an.stable_bf else "#b3202a")
        self.ed.coupure = self.an.coupure
        for k, c in self.c_voir.items():
            if libre:
                n = {"G": "Sonde 1", "ERR": "Sonde 2", "CMD": "Sonde 3"}.get(k, SYSTEMES[k][1])
                n = self.an.infos[k][1] if k in self.an.sys else n + " (absente)"
            else:
                n = SYSTEMES[k][1]
            c.configure(text=n, state="normal" if k in self.an.sys else "disabled")
        self.maj_courbes()
        self.a_tracer = set(self.cles_onglets)
        self.trace_visible()
        return True

    def maj_courbes(self):
        """Cases d'affichage des courbes, au-dessus du graphique temporel."""
        L = courbes_temps(self.an)
        if L != self.courbes:
            self.courbes, self.v_courbes = L, {}
            for w in self.f_courbes.winfo_children():
                w.destroy()
            for i, (k, nom, coul) in enumerate(L):
                f = ttk.Frame(self.f_courbes)
                f.grid(row=i // 4, column=i % 4, sticky="w", padx=(0, 16))
                tk.Frame(f, width=14, height=4, bg=coul).pack(side="left", padx=(0, 5))
                v = self.v_courbes[k] = tk.BooleanVar(self)
                ttk.Checkbutton(f, text=nom, variable=v, command=lambda k=k, v=v:
                                self.bascule_courbe(k, v.get())).pack(side="left")
        for k, v in self.v_courbes.items():
            v.set(k not in self.projet["caches"])

    def bascule_courbe(self, cle, visible):
        c = [k for k in self.projet["caches"] if k != cle]
        self.projet["caches"] = c if visible else c + [cle]
        self.recalcule()

    def trace_visible(self):
        cle = self.cles_onglets[self.onglets.index("current")]
        if self.an is None or cle not in self.a_tracer:
            return
        self.a_tracer.discard(cle)
        if cle == "resultats":
            y = self.resultats.yview()[0]
            self.remplir(self.resultats, self.an.compte_rendu())
            self.resultats.yview_moveto(y)
        elif cle in self.vues:
            fig, can, barre, cur = self.vues[cle]
            cur.oublie()
            trace_onglet(fig, self.an, cle)
            barre.update()
            can.draw_idle()

    def titre(self):
        n = os.path.basename(self.fichier) if self.fichier else "Sans titre"
        self.title("%s%s - %s" % ("*" if self.modifie() else "", n, APP_TITRE))

    def modifie(self):
        return hasattr(self, "sauve") and self.vers_projet() != self.sauve

    # ---- éditeur de schéma ----------------------------------------------------------
    def dessin_modifie(self):
        self.v["mode"].set("dessin")
        self.planifie(60)

    def reprendre_standard(self):
        if self.ed.d["blocs"] and not messagebox.askokcancel(
                APP_NOM, "Remplacer le schéma actuel par la boucle standard ?", parent=self):
            return
        self.ed.remplace(dessin_standard(self.vers_projet()))

    def effacer_schema(self):
        self.ed.remplace(dessin_vide())

    def editer_bloc(self, b):
        """Dialogue de réglage d'un bloc ; renvoie True s'il a été modifié."""
        d = self.dialogue(BLOCS[b["type"]][1])
        f = ttk.Frame(d)
        f.pack(fill="x")
        vs = {"nom": tk.StringVar(d, b["nom"])}
        ttk.Label(f, text="Nom affiché").grid(row=0, column=0, sticky="w", padx=(0, 8), pady=2)
        e = ttk.Entry(f, textvariable=vs["nom"], width=30)
        e.grid(row=0, column=1, pady=2)
        val = params_bloc(b)
        for i, (c, lab, _) in enumerate(BLOCS[b["type"]][3], 1):
            vs[c] = tk.StringVar(d, val[c])
            ttk.Label(f, text=lab).grid(row=i, column=0, sticky="w", padx=(0, 8), pady=2)
            if b["type"] == "som":
                w = ttk.Combobox(f, textvariable=vs[c], values=SIGNES, state="readonly", width=28)
            else:
                w = ttk.Entry(f, textvariable=vs[c], width=30)
            w.grid(row=i, column=1, pady=2)
            e = w if i == 1 else e
        if b["type"] == "C":
            ttk.Label(d, text="Le type, le gain K et les réglages se trouvent dans le panneau de "
                      "gauche.", wraplength=320).pack(pady=(8, 0))
        err = tk.Label(d, fg="#b3202a", bg=self.fond, wraplength=360, justify="left")
        err.pack(fill="x")
        r = []

        def ok():
            q = dict(b, nom=vs["nom"].get().strip(),
                     params={c: v.get() for c, v in vs.items() if c != "nom"})
            try:
                verifie_bloc(q, lire_parametres(self.v["params"].get()))
            except (ErreurSaisie, ArithmeticError) as x:
                return err.configure(text=str(x))
            b.update(q)
            r.append(True)
            d.destroy()
        self.boutons(d, "Valider", ok)
        e.focus_set()
        self.wait_window(d)
        self.feuille.focus_set()
        return bool(r)

    # ---- curseur de gain ----------------------------------------------------------
    def curseur_K(self, x):
        if self.charge or not self.winfo_viewable():
            return
        if self.base_K is None:
            try:
                self.base_K = float(self.v["K"].get().replace(",", "."))
            except ValueError:
                return
        self.v["K"].set(gain_curseur(self.base_K, float(x)))
        self.planifie(60)

    def relache_K(self, e=None):
        self.charge = True
        self.curseur.set(0)
        self.charge = False
        self.base_K = None

    # ---- fichiers -------------------------------------------------------------------
    def peut_perdre(self):
        if not self.modifie():
            return True
        r = messagebox.askyesnocancel(APP_NOM, "Enregistrer les modifications ?", parent=self)
        return r is not None and (not r or self.enregistrer())

    def nouveau(self):
        if self.peut_perdre():
            self.fichier = None
            self.vers_interface(projet_neuf())
            self.sauve = self.vers_projet()
            self.titre()

    def exemple(self, nom):
        if self.peut_perdre():
            self.fichier = None
            self.vers_interface(dict(projet_neuf(), titre=nom, **EXEMPLES[nom]))
            if self.projet["mode"] == "dessin":
                self.montre("editeur")
            self.sauve = self.vers_projet()
            self.titre()

    def ouvrir(self, chemin=None):
        if not self.peut_perdre():
            return
        chemin = chemin or filedialog.askopenfilename(parent=self, filetypes=[
            ("Projets " + APP_NOM, "*" + EXTENSION), ("Tous les fichiers", "*")])
        if not chemin:
            return
        try:
            p = projet_ouvrir(chemin)
        except (ErreurSaisie, OSError) as e:
            return messagebox.showerror(APP_NOM, "Ouverture impossible.\n%s" % e, parent=self)
        self.fichier = chemin
        self.vers_interface(p)
        self.sauve = self.vers_projet()
        recents_ajouter(chemin)
        self.titre()

    def maj_recents(self):
        self.m_recents.delete(0, "end")
        r = recents_lire()
        for c in r:
            self.m_recents.add_command(label=c, command=lambda c=c: self.ouvrir(c))
        if not r:
            self.m_recents.add_command(label="(aucun)", state="disabled")

    def enregistrer(self):
        if not self.fichier:
            return self.enregistrer_sous()
        self.projet = self.vers_projet()
        try:
            projet_enregistrer(self.projet, self.fichier)
        except OSError as e:
            messagebox.showerror(APP_NOM, "Enregistrement impossible.\n%s" % e, parent=self)
            return False
        self.sauve = self.vers_projet()
        recents_ajouter(self.fichier)
        self.titre()
        return True

    def enregistrer_sous(self):
        c = filedialog.asksaveasfilename(parent=self, defaultextension=EXTENSION, filetypes=[
            ("Projets " + APP_NOM, "*" + EXTENSION)])
        if not c:
            return False
        self.fichier = c
        return self.enregistrer()

    def importer(self):
        c = filedialog.askopenfilename(parent=self, filetypes=[
            ("Mesures", "*.csv *.txt *.dat"), ("Tous les fichiers", "*")])
        if c:
            self.projet["mesures"] = importer_mesures(c)
            self.montre("temps")
            self.recalcule()

    def retirer_mesures(self):
        self.projet["mesures"] = None
        self.recalcule()

    def analyse_a_jour(self):
        if not self.recalcule():
            messagebox.showwarning(APP_NOM, "Corrigez d'abord la saisie :\n%s" %
                                   self.etat.cget("text")[2:], parent=self)
            return False
        return True

    def choix_pages(self, titre, bouton, imprimantes=()):
        """Dialogue modal : pages du rapport et, au besoin, imprimante."""
        d = self.dialogue(titre)
        ttk.Label(d, text="Pages à inclure", style="Titre.TLabel").pack(anchor="w")
        vs = {}
        for k, n in PAGES:
            vs[k] = tk.BooleanVar(d, k != "notes" or bool(self.projet["notes"].strip()))
            ttk.Checkbutton(d, text=n, variable=vs[k]).pack(anchor="w")
        imp = tk.StringVar(d, imprimantes[0] if imprimantes else "")
        if imprimantes:
            ttk.Label(d, text="Imprimante", style="Titre.TLabel").pack(anchor="w", pady=(10, 2))
            ttk.Combobox(d, textvariable=imp, values=imprimantes, state="readonly").pack(fill="x")
        r = []

        def ok():
            r.append(([k for k, v in vs.items() if v.get()], imp.get()))
            d.destroy()
        self.boutons(d, bouton, ok)
        self.wait_window(d)
        return r[0] if r and r[0][0] else None

    def exporter(self):
        if not self.analyse_a_jour():
            return
        r = self.choix_pages("Exporter en PDF", "Exporter...")
        if not r:
            return
        c = filedialog.asksaveasfilename(parent=self, defaultextension=".pdf",
                                         filetypes=[("PDF", "*.pdf")])
        if c:
            exporter_pdf(c, self.an, r[0])
            if messagebox.askyesno(APP_NOM, "Le rapport PDF est créé. L'ouvrir ?", parent=self):
                ouvrir_fichier(c)

    def exporter_donnees(self, quoi):
        if not self.analyse_a_jour():
            return
        c = filedialog.asksaveasfilename(parent=self, defaultextension=".csv",
                                         filetypes=[("CSV", "*.csv")])
        if c:
            exporter_csv(c, self.an, quoi)

    def imprimer(self):
        if not self.analyse_a_jour():
            return
        liste = []
        cups = not sys.platform.startswith("win") and shutil.which("lp")
        if cups and shutil.which("lpstat"):
            env = dict(os.environ, LC_ALL="C")
            q = lambda *a: subprocess.run(["lpstat", *a], capture_output=True, text=True, env=env,
                                          timeout=10).stdout
            try:
                liste = [l.strip() for l in q("-e").splitlines() if l.strip()]
                defaut = q("-d").partition(":")[2].strip()
                liste.sort(key=lambda x: x != defaut)
            except (OSError, subprocess.TimeoutExpired):
                pass
        r = self.choix_pages("Imprimer", "Imprimer", liste)
        if not r:
            return
        f = os.path.join(tempfile.mkdtemp(prefix="analysys_"), "rapport.pdf")
        exporter_pdf(f, self.an, r[0])
        if sys.platform.startswith("win"):
            try:
                os.startfile(f, "print")
                return
            except OSError:
                pass        # aucun lecteur PDF ne déclare la commande « print »
        elif liste:
            q = subprocess.run(["lp", "-d", r[1], f], capture_output=True, text=True)
            if q.returncode == 0:
                return messagebox.showinfo(APP_NOM, "Document envoyé à %s." % r[1], parent=self)
        messagebox.showinfo(APP_NOM, "L'impression directe n'est pas disponible sur ce poste.\n"
                            "Le rapport va s'ouvrir dans votre lecteur PDF : utilisez sa commande "
                            "Imprimer.", parent=self)
        ouvrir_fichier(f)

    def quitter(self):
        if self.peut_perdre():
            self.destroy()

    # ---- dialogues --------------------------------------------------------------------
    def dialogue(self, titre):
        d = tk.Toplevel(self, bg=self.fond, padx=14, pady=12)
        d.title(titre)
        d.transient(self)
        d.resizable(False, False)
        d.bind("<Escape>", lambda e: d.destroy())
        d.geometry("+%d+%d" % (self.winfo_rootx() + 220, self.winfo_rooty() + 90))
        d.wait_visibility()
        d.grab_set()
        d.focus_set()
        return d

    def boutons(self, d, texte, cmd):
        f = ttk.Frame(d)
        f.pack(fill="x", pady=(12, 0))
        ttk.Button(f, text="Annuler", command=d.destroy).pack(side="right")
        ttk.Button(f, text=texte, command=cmd).pack(side="right", padx=6)
        d.bind("<Return>", lambda e: cmd())

    def memoriser(self):
        if not self.analyse_a_jour():
            return
        if len(self.projet["refs"]) >= len(STYLES_REF):
            return messagebox.showinfo(APP_NOM, "%d réglages sont déjà mémorisés. Effacez-les dans "
                                       "le menu Outils." % len(STYLES_REF), parent=self)
        d = self.dialogue("Mémoriser le réglage")
        ttk.Label(d, text="Nom affiché dans les légendes").pack(anchor="w")
        v = tk.StringVar(d, "%s, K = %s" % (self.projet["type"], self.projet["K"]))
        e = ttk.Entry(d, textvariable=v, width=40)
        e.pack(pady=4)
        e.focus_set()
        e.select_range(0, "end")

        def ok():
            self.projet["refs"] = self.projet["refs"] + [{
                "nom": (v.get().strip() or "Réglage").replace("$", ""),
                "projet": {k: self.projet[k] for k in CLES_SYSTEME}}]
            d.destroy()
            self.recalcule()
        self.boutons(d, "Mémoriser", ok)

    def effacer_refs(self):
        self.projet["refs"] = []
        self.projet["caches"] = [k for k in self.projet["caches"] if not k.startswith("ref")]
        self.recalcule()

    def assistant(self):
        if not self.analyse_a_jour():
            return
        d = self.dialogue("Assistant de réglage")
        ttk.Label(d, text="Méthode", style="Titre.TLabel").pack(anchor="w")
        m = tk.StringVar(d, next(iter(REGLAGES)))
        ttk.Combobox(d, textvariable=m, values=list(REGLAGES), state="readonly", width=46).pack(
            fill="x", pady=4)
        f = ttk.Frame(d)
        f.pack(fill="x")
        champs = {}

        def maj(*a):
            for w in f.winfo_children():
                w.destroy()
            champs.clear()
            for i, (c, lab, x) in enumerate(REGLAGES[m.get()]):
                champs[c] = tk.StringVar(d, x)
                ttk.Label(f, text=lab).grid(row=i, column=0, sticky="w", padx=(0, 8), pady=2)
                ttk.Entry(f, textvariable=champs[c], width=10).grid(row=i, column=1)
        m.trace_add("write", maj)
        maj()
        res = tk.Label(d, text="", justify="left", anchor="w", bg=self.fond, wraplength=460)
        res.pack(fill="x", pady=(8, 0))

        def ok():
            try:
                ch, msg = regler(self.projet, m.get(), {c: v.get() for c, v in champs.items()})
            except ErreurSaisie as e:
                return res.configure(text=str(e), fg="#b3202a")
            res.configure(text=msg, fg=ENCRE)
            self.vers_interface(dict(self.vers_projet(), **ch))
        b = ttk.Frame(d)
        b.pack(fill="x", pady=(12, 0))
        ttk.Button(b, text="Fermer", command=d.destroy).pack(side="right")
        ttk.Button(b, text="Appliquer", command=ok).pack(side="right", padx=6)

    def aide(self):
        d = tk.Toplevel(self)
        d.title("Mode d'emploi")
        d.geometry("680x560")
        self.remplir(self._texte(d), AIDE)

    def a_propos(self):
        d = self.dialogue("À propos")
        tk.Label(d, image=self.icones[1], bg=self.fond).pack(pady=(4, 8))
        tk.Label(d, text="%s %s" % (APP_NOM, APP_VERSION), bg=self.fond,
                 font=(self.famille, 14, "bold")).pack()
        tk.Label(d, text="Analyse temporelle et fréquentielle des systèmes asservis", bg=self.fond
                 ).pack(pady=4)
        tk.Label(d, text=A_PROPOS, bg=self.fond, font=(self.famille, 11)).pack(pady=8, padx=20)
        ttk.Button(d, text="Fermer", command=d.destroy).pack(pady=(6, 0))


def main():
    identite_windows("tkinter")
    Application(sys.argv[1] if len(sys.argv) > 1 else None).mainloop()


if __name__ == "__main__":
    main()
