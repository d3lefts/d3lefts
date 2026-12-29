import VolumeII.Interrogation
namespace VolumeII.Sample2
open Bench
set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

def first : List ℕ := [
  0, 4, 6, 5, 15, 15]

def second : List ℕ := [
  0, 4, 6, 5, 15]

def tree : Plan :=
  (.ask 0 (.ask 1 (.ask 2 (.leaf 0)
  (.leaf 4))
  (.leaf 6))
  (.ask 1 (.leaf 5)
  (.leaf 15)))

def pairs : List (ℕ × ℕ) := [
  (15, 0), (15, 4), (15, 5), (15, 6), (15, 15)]

def clean : List ℕ := [0, 1, 2]
def essentials : List (ℕ × ℕ) := [(0, 4), (1, 4), (2, 0)]
def truth : ℕ := 4
def others : List ℕ := [0, 5, 6]

end VolumeII.Sample2
