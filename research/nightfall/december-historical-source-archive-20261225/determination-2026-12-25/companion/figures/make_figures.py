#!/usr/bin/env python3
"""Figures of Conditional Realism. orders.pdf is computed from unit-normal advances in flat spacetime;
information.pdf uses ../verify/information_data.json written by information.py."""
import json, os, numpy as np, matplotlib
matplotlib.use('Agg'); import matplotlib.pyplot as plt
here = os.path.dirname(os.path.abspath(__file__))
plt.rcParams.update({'font.family': 'serif', 'font.serif': ['DejaVu Serif'], 'mathtext.fontset': 'cm', 'font.size': 9, 'axes.edgecolor': '#666666', 'axes.linewidth': .7, 'xtick.color': '#666666', 'ytick.color': '#666666', 'pdf.fonttype': 42})
INK, MUTE, C1, C2, C3 = '#191919', '#666666', '#257de0', '#f47230', '#00b894'

# ---- two orders of advancing clocks ----
x = np.linspace(-2.4, 2.4, 1201); bump = lambda c, w, a: (lambda y: a*np.exp(-((y - c)/w)**2)); A, B = bump(-.5, .85, .36), bump(.5, .85, .36)
def advance(X, T, n):
    dX, dT = np.gradient(X), np.gradient(T); r = np.sqrt(dX**2 - dT**2); return X + n*dT/r, T + n*dX/r
Xa, Ta = advance(x, 0*x, A(x)); Xab, Tab = advance(Xa, Ta, B(x)); Xb, Tb = advance(x, 0*x, B(x)); Xba, Tba = advance(Xb, Tb, A(x))
fig, ax = plt.subplots(figsize=(6.1, 2.75)); ax.plot(x, 0*x, color=MUTE, lw=1.2); ax.plot(Xa, Ta, color=C1, lw=1.1, ls=(0, (4, 3))); ax.plot(Xb, Tb, color=C2, lw=1.1, ls=(0, (4, 3)))
ax.plot(Xab, Tab, color=INK, lw=1.6)
for x0 in np.linspace(-1.2, 1.2, 7):
    i = np.argmin(abs(x - x0)); ax.plot([x[i], Xa[i], Xab[i]], [0, Ta[i], Tab[i]], color=C1, lw=.9, alpha=.8); ax.plot([x[i], Xb[i], Xba[i]], [0, Tb[i], Tba[i]], color=C2, lw=.9, alpha=.8)
    ax.plot(x[i], 0, 'o', color=INK, ms=3.5); ax.plot(Xab[i], Tab[i], 'o', color=C1, ms=6, mec='white', mew=.8); ax.plot(Xba[i], Tba[i], 'D', color=C2, ms=5, mec='white', mew=.8)
ax.text(2.45, 0, 'first instant', va='center', fontsize=8.5, color=INK)
ax.annotate('second instant,\nthe same for both orders', xy=(1.3, float(np.interp(1.3, Xab, Tab))), xytext=(1.95, .47), fontsize=8.5, color=INK, va='center', arrowprops=dict(arrowstyle='-', color=MUTE, lw=.7))
ax.plot([-2.42], [.62], 'o', color=C1, ms=6, mec='white'); ax.text(-2.3, .62, 'left clocks advance first', fontsize=8.5, va='center', color=INK); ax.plot([-2.42], [.53], 'D', color=C2, ms=5, mec='white'); ax.text(-2.3, .53, 'right clocks advance first', fontsize=8.5, va='center', color=INK)
ax.set_xlim(-2.55, 3.55); ax.set_ylim(-.06, .68); ax.axis('off'); fig.tight_layout(pad=.2); fig.savefig(os.path.join(here, 'orders.pdf'), metadata={'CreationDate': None}); fig.savefig(os.path.join(here, 'orders.png'), dpi=170); plt.close(fig)

# ---- metric function of a gravitational pulse from relative entropies ----
D = json.load(open(os.path.join(here, '..', 'verify', 'information_data.json')))
nu = lambda T, R: (lambda q: (1 - 2*R*R*((1 + R*R - T*T)**2 - 4*T*T)/q**2 + (R*R - T*T - 1)/np.sqrt(q))/2)((1 + R*R - T*T)**2 + 4*T*T)
fig, ax = plt.subplots(figsize=(6.1, 3.0)); R = np.linspace(0, 3.5, 700)
for T, col, mk, lab in (('0', C1, 'o', r'$T=0$'), ('1', C2, 's', r'$T=a$'), ('2', C3, '^', r'$T=2a$')):
    ax.plot(R, nu(float(T), R), color=col, lw=1.8); p = np.array(D[T]); ax.plot(p[:, 0], p[:, 1], mk, color=col, ms=5.2, mec='white', mew=.7)
ax.text(1.17, .265, r'$T=0$', color=INK, fontsize=9.5); ax.text(.5, .245, r'$T=a$', color=INK, ha='right', fontsize=9.5); ax.text(1.62, .245, r'$T=2a$', color=INK, fontsize=9.5)
ax.plot([], [], color=MUTE, lw=1.8, label='exact solution'); ax.plot([], [], 'o', color=MUTE, ms=5.2, mec='white', label='from relative entropies of the chain'); ax.legend(frameon=False, loc='lower right', fontsize=8.5, handlelength=1.6)
ax.set_xlim(0, 3.5); ax.set_ylim(0, 1); ax.set_xlabel(r'radius $R/a$', color=INK); ax.set_ylabel(r'metric function $\nu/\nu_\infty$', color=INK); ax.grid(axis='y', color='#e6e6e6', lw=.6); ax.set_axisbelow(True)
for s in ('top', 'right'): ax.spines[s].set_visible(False)
fig.tight_layout(pad=.4); fig.savefig(os.path.join(here, 'information.pdf'), metadata={'CreationDate': None}); fig.savefig(os.path.join(here, 'information.png'), dpi=170)
print('two orders: largest separation of the two final surfaces %.3f, largest displacement of an observer %.3f' % (np.abs(np.interp(Xab, Xba, Tba) - Tab).max(), np.abs(Xab - Xba).max()))
