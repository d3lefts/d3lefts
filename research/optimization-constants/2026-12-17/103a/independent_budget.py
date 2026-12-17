"""Integer-scaled exponent audit; independent of Fraction-based check_scales."""
m=67
# Units of 1/m in the exponents.
U=3*m-2
BB=U+2*m
radix=BB+m
H=m*radix+m
M=m*U
window= m*radix
q=2*H-M-3*m
box=H+q
T=3*box-window
assert T==2603*m
# Check each i,j term separately, including both label multiplicity charges.
for j in range(m+1):
 for i in range(m+2):
  rpower=(i-2*max(i-1-j,0))*m
  bpower=j*(BB-2*U)
  all_equal=rpower+bpower-6*m
  assert all_equal<=-3*m,(i,j,all_equal)
  if i<=2 and j<=2:
   two_equal=(i-max(i,j)-3)*m+bpower
   assert two_equal<=-3*m,(i,j,two_equal)
# Negative control: increasing the reduction 2/m to 3/m breaks the all-equal term.
assert (m+1 - 6)*m + m*(3-m) > -3*m
print("PASS: all 4692 depth terms and the exact budget negative control")
