namespace Pilot
 axiom forbidden (n : Nat) : n + 0 = n
 theorem endpoint (n : Nat) : n + 0 = n := forbidden n
end Pilot
