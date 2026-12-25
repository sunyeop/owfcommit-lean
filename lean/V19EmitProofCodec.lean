import V19CampaignProofNode
import V19ResponderProofOption

/-! A measured row carries its public prefix, the next target, and
the updated sender coordinate. The prefix is in transcript order. -/
namespace OwfCommit.V19EmitProofCodec

open ClassicalInteraction
open V19CampaignProofNode (Row)
open V19StackProofCode (Word)
open V19RoutineProofSlice (joinWords)
open V19RoutineProofTrace (record)
noncomputable section

def coordinate (x : Transcript × Message) : Word :=
  joinWords (record x.1) x.2

def encode {w : ℕ} (x : Row (Transcript × Message) w) : Word :=
  joinWords (List.ofFn x.1 ++ [x.2.1]) (joinWords (List.ofFn x.2.2.2)
    (coordinate x.2.2.1))

def output {w : ℕ} := V19ResponderProofOption.encode (@encode w)

theorem carry {w : ℕ} (h : Bits w) (b : Bool) (q : Transcript × Message) (y : Bits (w+1)) :
    output (some (h,b,q,y)) =
      true :: joinWords (List.ofFn h ++ [b]) (joinWords (List.ofFn y) (joinWords (record q.1) q.2)) :=
  rfl

end
end OwfCommit.V19EmitProofCodec
