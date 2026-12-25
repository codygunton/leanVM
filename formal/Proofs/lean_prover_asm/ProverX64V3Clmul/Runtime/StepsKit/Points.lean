module

public import Bridge.ProverAsm.Statement.Commit.X64
public import ProverX64V3Clmul.Runtime.StepsKit.Layout

/-!
# The points of a trampoline that calls the sink once a block

A trampoline runs a claim's blocks `c.start, …, c.stop - 1` in turn: its own code up to the sink's call, the call, and
after the last call its own code to the return. The claim's segments are `tsegs` (`Layout`); a boundary is a point `Pt`,
`posOf` gives its index, and distinct valid points have distinct indices (`posOf_inj`). `KitM` builds the machine's
`CodeSteps` on them.
-/

namespace ProverX64V3Clmul.Runtime.StepsKit

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Statement.Commit
  ProverAsm.Statement.Commit.X64

@[expose] public section

/-! ## The sink's realization and the trampoline's own code -/

/-- **The sink's realization of its claims' steps** (`SinkStepsRealized`'s witnesses). -/
structure SinkW (Loc : Type) where
  bsteps : Claim → Nat → List (DataMem × Loc → DataMem × Loc)
  Rep : DataMem → DataMem × (Claim → Loc) → Prop
  Bl : Claim → Nat → Loc → Prop
  Rd : Claim → Nat → RtState → MachineData → Nat → DataMem × (Claim → Loc) → BitVec 64 → Prop
  Wr : Claim → Nat → RtState → MachineData → Nat → DataMem × (Claim → Loc) → BitVec 64 → Prop
  segs : Claim → Nat → List (List (DataMem × Loc → DataMem × Loc))
  At : Claim → Nat → RtState → MachineData → Nat → MachineState → DataMem × (Claim → Loc) → Prop

/-- **The trampoline's own code**, for a claim `c` entered from `m0`:
- `E M s`: the envelope on the memory `M` and the model's state `s`, kept by every segment (the runtime from
  `drain`'s entry, the memory off the job's bytes against the model's);
- `Mid c m0 i`: the start of block `i`'s own code (`i = c.stop`: the code after the last call);
- `Call c m0 i σ m1`: what the trampoline keeps across block `i`'s call, entered at `m1` with the runtime at
  `σ`; `Kf c m0 i m1 M s`: what it needs of the memory `M` and the model's state `s` during the call (its frame,
  and facts of the model that the call's steps keep, as the readiness of the claim's later blocks);
- `Rd`, `Wr`: the own code's access sets from block `i`'s start;
- `Priv`: the claim's private bytes. -/
structure Own (Loc : Type) where
  E : DataMem → DataMem × (Claim → Loc) → Prop
  Mid : Claim → MachineData → Nat → MachineState → DataMem × (Claim → Loc) → Prop
  Call : Claim → MachineData → Nat → RtState → MachineData → Prop
  Kf : Claim → MachineData → Nat → MachineData → DataMem → DataMem × (Claim → Loc) → Prop
  Rd : Claim → MachineData → Nat → DataMem × (Claim → Loc) → BitVec 64 → Prop
  Wr : Claim → MachineData → Nat → DataMem × (Claim → Loc) → BitVec 64 → Prop
  Priv : Claim → MachineData → BitVec 64 → Prop

/-- A boundary of a claim: the start of block `i`'s own code, boundary `b` of block `i`'s call, or the
return. -/
inductive Pt where
  | own (i : Nat)
  | call (i b : Nat)
  | ret

section
variable {Loc : Type} (w : SinkW Loc) (o : Own Loc)

/-- The claim's segments (`segsFrom`). -/
def tsegs (c : Claim) : List (List (DataMem × Loc → DataMem × Loc)) :=
  segsFrom (w.segs c) c.start (c.stop - c.start)

/-- A point's index among the claim's boundaries. -/
def posOf (c : Claim) : Pt → Nat
  | .own i => pos (w.segs c) c.start i
  | .call i b => pos (w.segs c) c.start i + 1 + b
  | .ret => pos (w.segs c) c.start c.stop + 1

/-- The points of a claim. -/
def Valid (c : Claim) : Pt → Prop
  | .own i => c.start ≤ i ∧ i ≤ c.stop
  | .call i b => c.start ≤ i ∧ i < c.stop ∧ b < (w.segs c i).length
  | .ret => c.start ≤ c.stop

/-- The representation: the sink's, and the envelope. -/
def Rep (M : DataMem) (s : DataMem × (Claim → Loc)) : Prop := w.Rep M s ∧ o.E M s

/-- The claim returned to `m0`'s return address, the representation holding. -/
def Ret (m0 : MachineData) (st : MachineState) (s : DataMem × (Claim → Loc)) : Prop :=
  st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ Saved m0 st.data ∧ st.data.df = false ∧
    Rep w o st.data.dmem s

/-- The machine at a point. -/
def AtP (c : Claim) (m0 : MachineData) : Pt → MachineState → DataMem × (Claim → Loc) → Prop
  | .own i, st, s => o.Mid c m0 i st s ∧ w.Bl c i (s.2 c) ∧ Rep w o st.data.dmem s
  | .call i b, st, s => ∃ σ m1, o.Call c m0 i σ m1 ∧ w.At c i σ m1 b st s ∧ o.Kf c m0 i m1 st.data.dmem s ∧
      o.E st.data.dmem s
  | .ret, st, s => Ret w o m0 st s

/-- The bytes the claim may read at a point. -/
def RdP (c : Claim) (m0 : MachineData) : Pt → DataMem × (Claim → Loc) → BitVec 64 → Prop
  | .own i, s, q => o.Rd c m0 i s q
  | .call i b, s, q => ∃ σ m1, o.Call c m0 i σ m1 ∧ w.Rd c i σ m1 b s q
  | .ret, _, _ => False

/-- The bytes the claim may write at a point. -/
def WrP (c : Claim) (m0 : MachineData) : Pt → DataMem × (Claim → Loc) → BitVec 64 → Prop
  | .own i, s, q => o.Wr c m0 i s q
  | .call i b, s, q => ∃ σ m1, o.Call c m0 i σ m1 ∧ w.Wr c i σ m1 b s q
  | .ret, _, _ => False

/-- `CodeSteps.At`: the machine at the point of index `p`. -/
def At (c : Claim) (m0 : MachineData) (p : Nat) (st : MachineState) (s : DataMem × (Claim → Loc)) : Prop :=
  ∃ pt, Valid w c pt ∧ posOf w c pt = p ∧ AtP w o c m0 pt st s

/-- `CodeSteps.Rd`. -/
def Rd (c : Claim) (m0 : MachineData) (p : Nat) (s : DataMem × (Claim → Loc)) (q : BitVec 64) : Prop :=
  ∃ pt, Valid w c pt ∧ posOf w c pt = p ∧ RdP w o c m0 pt s q

/-- `CodeSteps.Wr`. -/
def Wr (c : Claim) (m0 : MachineData) (p : Nat) (s : DataMem × (Claim → Loc)) (q : BitVec 64) : Prop :=
  ∃ pt, Valid w c pt ∧ posOf w c pt = p ∧ WrP w o c m0 pt s q

theorem length_tsegs (c : Claim) (h : c.start ≤ c.stop) :
    (tsegs w c).length = pos (w.segs c) c.start c.stop + 1 := by
  rw [tsegs, length_segsFrom, Nat.add_sub_cancel' h]

/-- The call's boundaries lie before the next block's start. -/
theorem pos_call_lt {c : Claim} {i b : Nat} (h : c.start ≤ i) (hb : b < (w.segs c i).length) :
    pos (w.segs c) c.start i + 1 + b < pos (w.segs c) c.start (i + 1) := by
  rw [pos_succ _ h]
  omega

theorem pos_le {c : Claim} {i i' : Nat} (h : c.start ≤ i) (h' : i ≤ i') :
    pos (w.segs c) c.start i ≤ pos (w.segs c) c.start i' := by
  have := pos_mono (w.segs c) h (i' - i)
  rw [Nat.add_sub_cancel' h'] at this
  omega

theorem pos_lt {c : Claim} {i i' : Nat} (h : c.start ≤ i) (h' : i < i') :
    pos (w.segs c) c.start i < pos (w.segs c) c.start i' := by
  have := pos_mono (w.segs c) h (i' - i)
  rw [Nat.add_sub_cancel' (Nat.le_of_lt h')] at this
  omega

/-- **Distinct points have distinct indices.** -/
theorem posOf_inj {c : Claim} : ∀ {p p' : Pt}, Valid w c p → Valid w c p' → posOf w c p = posOf w c p' → p = p'
  | .own i, .own i', ⟨h1, _⟩, ⟨h1', _⟩, he => by
    simp only [posOf] at he
    rcases Nat.lt_trichotomy i i' with hl | rfl | hl
    · exact absurd he (Nat.ne_of_lt (pos_lt w h1 hl))
    · rfl
    · exact absurd he.symm (Nat.ne_of_lt (pos_lt w h1' hl))
  | .own i, .call i' b', ⟨h1, _⟩, ⟨h1', _, hb'⟩, he => by
    simp only [posOf] at he
    rcases Nat.lt_or_ge i' i with hl | hl
    · have := pos_call_lt w h1' hb'
      have := pos_le w (c := c) (i := i' + 1) (by omega) hl
      omega
    · have := pos_le w h1 hl
      omega
  | .own i, .ret, ⟨h1, h2⟩, _, he => by
    simp only [posOf] at he
    have := pos_le w h1 h2
    omega
  | .call i b, .own i', ⟨h1, _, hb⟩, ⟨h1', _⟩, he => by
    simp only [posOf] at he
    rcases Nat.lt_or_ge i i' with hl | hl
    · have := pos_call_lt w h1 hb
      have := pos_le w (c := c) (i := i + 1) (by omega) hl
      omega
    · have := pos_le w h1' hl
      omega
  | .call i b, .call i' b', ⟨h1, _, hb⟩, ⟨h1', _, hb'⟩, he => by
    simp only [posOf] at he
    rcases Nat.lt_trichotomy i i' with hl | rfl | hl
    · have := pos_call_lt w h1 hb
      have := pos_le w (c := c) (i := i + 1) (by omega) hl
      omega
    · rw [Nat.add_left_cancel he]
    · have := pos_call_lt w h1' hb'
      have := pos_le w (c := c) (i := i' + 1) (by omega) hl
      omega
  | .call i b, .ret, ⟨h1, h2, hb⟩, _, he => by
    simp only [posOf] at he
    have := pos_call_lt w h1 hb
    have := pos_le w (c := c) (i := i + 1) (by omega) h2
    omega
  | .ret, .own i', _, ⟨h1', h2'⟩, he => by
    simp only [posOf] at he
    have := pos_le w h1' h2'
    omega
  | .ret, .call i' b', _, ⟨h1', h2', hb'⟩, he => by
    simp only [posOf] at he
    have := pos_call_lt w h1' hb'
    have := pos_le w (c := c) (i := i' + 1) (by omega) h2'
    omega
  | .ret, .ret, _, _, _ => rfl

end

section
variable {Loc : Type} {w : SinkW Loc}

theorem valid_ret {c : Claim} : ∀ {pt : Pt}, Valid w c pt → Valid w c .ret
  | .own _, ⟨h1, h2⟩ => Nat.le_trans h1 h2
  | .call _ _, ⟨h1, h2, _⟩ => by simp only [Valid]; omega
  | .ret, h => h


end

end

end ProverX64V3Clmul.Runtime.StepsKit
