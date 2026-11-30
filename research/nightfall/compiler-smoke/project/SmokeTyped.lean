import SmokeStatements
namespace Nightfall.CompilerSmoke
theorem typed : claim := by
  intro n
  simp only [core]
theorem conditional (h : claim) : claim := h
end Nightfall.CompilerSmoke
