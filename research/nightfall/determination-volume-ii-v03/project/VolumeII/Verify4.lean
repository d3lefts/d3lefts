import VolumeII.Catalog
import VolumeII.Sample4
namespace VolumeII.Bench4
open Bench Sample4 Questions
set_option maxRecDepth 65536
set_option maxHeartbeats 110000000

theorem source : families 4 = (first,second) := by decide +kernel
theorem setup : (Panel.queries 4).length = 38 ∧ columns 4 = clean ∧
    essentials.map Prod.fst = clean ∧ clean.toFinset.card = 20 ∧
    pairs.length = 989 := by decide +kernel
theorem depth : legal 38 tree 13 = true ∧ leaves tree = pairs.length := by decide +kernel
theorem instancePart0 : witnesses ((pairs.drop 0).take 110) first second = true := by decide +kernel
theorem instancePart1 : witnesses ((pairs.drop 110).take 110) first second = true := by decide +kernel
theorem instancePart2 : witnesses ((pairs.drop 220).take 110) first second = true := by decide +kernel
theorem instancePart3 : witnesses ((pairs.drop 330).take 110) first second = true := by decide +kernel
theorem instancePart4 : witnesses ((pairs.drop 440).take 110) first second = true := by decide +kernel
theorem instancePart5 : witnesses ((pairs.drop 550).take 110) first second = true := by decide +kernel
theorem instancePart6 : witnesses ((pairs.drop 660).take 110) first second = true := by decide +kernel
theorem instancePart7 : witnesses ((pairs.drop 770).take 110) first second = true := by decide +kernel
theorem instancePart8 : witnesses ((pairs.drop 880).take 110) first second = true := by decide +kernel

theorem instances : witnesses pairs first second = true := by
  have decomp : pairs = ((pairs.drop 0).take 110) ++
      ((pairs.drop 110).take 110) ++
      ((pairs.drop 220).take 110) ++
      ((pairs.drop 330).take 110) ++
      ((pairs.drop 440).take 110) ++
      ((pairs.drop 550).take 110) ++
      ((pairs.drop 660).take 110) ++
      ((pairs.drop 770).take 110) ++
      ((pairs.drop 880).take 110) := by decide +kernel
  rw [decomp]
  have splitWitness (a b : List (ℕ × ℕ)) : witnesses (a++b) first second = (witnesses a first second && witnesses b first second) := by simp [witnesses]
  simp only [splitWitness,instancePart0,instancePart1,instancePart2,instancePart3,instancePart4,instancePart5,instancePart6,instancePart7,instancePart8,Bool.and_true]
theorem separate : Bench.unique (presented pairs) clean := by unfold Bench.unique; decide +kernel
theorem forcedPairs : necessary (presented pairs) essentials = true := by decide +kernel

theorem hard : truth ∈ presented pairs ∧ others ⊆ presented pairs ∧ truth ∉ others ∧
    others.toFinset.card = 13 ∧ ∀ i : Fin 38,
    (others.toFinset.filter fun x => bit 38 i x ≠ bit 38 i truth).card ≤ 1 := by decide +kernel

theorem part0 : fits tree ((first.drop 0).take 7) second = true := by decide +kernel
theorem part1 : fits tree ((first.drop 7).take 7) second = true := by decide +kernel
theorem part2 : fits tree ((first.drop 14).take 7) second = true := by decide +kernel
theorem part3 : fits tree ((first.drop 21).take 7) second = true := by decide +kernel
theorem part4 : fits tree ((first.drop 28).take 7) second = true := by decide +kernel
theorem part5 : fits tree ((first.drop 35).take 7) second = true := by decide +kernel
theorem part6 : fits tree ((first.drop 42).take 7) second = true := by decide +kernel
theorem part7 : fits tree ((first.drop 49).take 7) second = true := by decide +kernel
theorem part8 : fits tree ((first.drop 56).take 7) second = true := by decide +kernel
theorem part9 : fits tree ((first.drop 63).take 7) second = true := by decide +kernel
theorem part10 : fits tree ((first.drop 70).take 7) second = true := by decide +kernel
theorem part11 : fits tree ((first.drop 77).take 7) second = true := by decide +kernel
theorem part12 : fits tree ((first.drop 84).take 7) second = true := by decide +kernel
theorem part13 : fits tree ((first.drop 91).take 7) second = true := by decide +kernel
theorem part14 : fits tree ((first.drop 98).take 7) second = true := by decide +kernel
theorem part15 : fits tree ((first.drop 105).take 7) second = true := by decide +kernel
theorem part16 : fits tree ((first.drop 112).take 7) second = true := by decide +kernel
theorem part17 : fits tree ((first.drop 119).take 7) second = true := by decide +kernel
theorem part18 : fits tree ((first.drop 126).take 7) second = true := by decide +kernel
theorem part19 : fits tree ((first.drop 133).take 7) second = true := by decide +kernel
theorem part20 : fits tree ((first.drop 140).take 7) second = true := by decide +kernel
theorem part21 : fits tree ((first.drop 147).take 7) second = true := by decide +kernel
theorem part22 : fits tree ((first.drop 154).take 7) second = true := by decide +kernel
theorem part23 : fits tree ((first.drop 161).take 7) second = true := by decide +kernel

theorem completePlan : fits tree first second = true := by
  have decomp : first = ((first.drop 0).take 7) ++
      ((first.drop 7).take 7) ++
      ((first.drop 14).take 7) ++
      ((first.drop 21).take 7) ++
      ((first.drop 28).take 7) ++
      ((first.drop 35).take 7) ++
      ((first.drop 42).take 7) ++
      ((first.drop 49).take 7) ++
      ((first.drop 56).take 7) ++
      ((first.drop 63).take 7) ++
      ((first.drop 70).take 7) ++
      ((first.drop 77).take 7) ++
      ((first.drop 84).take 7) ++
      ((first.drop 91).take 7) ++
      ((first.drop 98).take 7) ++
      ((first.drop 105).take 7) ++
      ((first.drop 112).take 7) ++
      ((first.drop 119).take 7) ++
      ((first.drop 126).take 7) ++
      ((first.drop 133).take 7) ++
      ((first.drop 140).take 7) ++
      ((first.drop 147).take 7) ++
      ((first.drop 154).take 7) ++
      ((first.drop 161).take 7) := by decide +kernel
  rw [decomp]
  simp only [fits_append,part0,part1,part2,part3,part4,part5,part6,part7,part8,part9,part10,part11,part12,part13,part14,part15,part16,part17,part18,part19,part20,part21,part22,part23,Bool.and_true]
end VolumeII.Bench4
