import VolumeII.Interrogation
namespace VolumeII.Sample1
open Bench
set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

def first : List ℕ := [
  0, 1, 1]

def second : List ℕ := [
  0, 1]

def tree : Plan :=
  (.ask 0 (.leaf 0)
  (.leaf 1))

def pairs : List (ℕ × ℕ) := [
  (1, 0), (1, 1)]

def clean : List ℕ := [0]
def essentials : List (ℕ × ℕ) := [(0, 0)]
def truth : ℕ := 1
def others : List ℕ := [0]

end VolumeII.Sample1
