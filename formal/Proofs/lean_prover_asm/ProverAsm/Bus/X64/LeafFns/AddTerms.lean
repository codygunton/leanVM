module

public import ProverAsm.Bus.X64.LeafFns.Kit
public import ProverAsm.Bus.X64.Balance.Steps.DeltaSum

/-!
# A `Vec` of leaf terms and its buffer's elements

- `Room`: what a `Vec`'s header says of its buffer; `Arr`: its terms; `ArrX`: all but one;
- `opIn1`, `opIn2`: one element of the buffer open, and two;
- `other`: an element's bytes are in the buffer and off another element's;
- `cmp_iff`, `neg_eval`: what a branch's condition says.
-/

namespace ProverAsm.Bus.X64.LeafFns

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Bus.X64.LayoutOf.Body (Blk blks inRegions_nil vblk)
open ProverAsm.Contract.Bus.Callees (TermAt TermsAt)
open ProverAsm.Model.Bus.Leaves (Term Source addTerm swapRemove)
open ProverAsm.Bus.X64.Balance.Steps (Moved term_move)
open ProverAsm.Contract.Prove.EntryImage (inRange_base)

@[expose] public section

/-- **A buffer's room**: `n` elements of its `cap`, where it lies. -/
structure Room (n : Nat) (tp : BitVec 64) (cap : Nat) : Prop where
  le : n ≤ cap
  lt : cap < 2 ^ 63
  ne : tp ≠ 0
  al : tp.toNat % 8 = 0
  top : tp.toNat + 48 * cap < 2 ^ 64

/-- The terms `ts` from `tp`. -/
def Arr (d : DataMem) (tp : BitVec 64) (ts : Array Term) : Prop :=
  ∀ i (h : i < ts.size), TermAt d (off tp (48 * i)) ts[i]

/-- All but number `e`. -/
def ArrX (d : DataMem) (tp : BitVec 64) (ts : Array Term) (e : Nat) : Prop :=
  ∀ i (h : i < ts.size), i ≠ e → TermAt d (off tp (48 * i)) ts[i]

end

public section

variable {n cap e e' : Nat} {tp : BitVec 64} {ts : Array Term} {d d' : DataMem}

theorem vblk_pos {q : BitVec 64} {m c : Nat} (h : 0 < c) : vblk q m c = [(q, m * c)] := by
  unfold vblk
  rw [ite_eq_right (by omega)]

theorem Room.addr (h : Room n tp cap) (he : e < cap) : (off tp (48 * e)).toNat = tp.toNat + 48 * e ∧
    NoWrap (off tp (48 * e)) 48 := by
  have := h.top
  have h1 : (off tp (48 * e)).toNat = tp.toNat + 48 * e := NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
  exact ⟨h1, by unfold NoWrap; omega⟩

theorem Room.mem (h : Room n tp cap) (he : e < cap) {y : BitVec 64} (hy : InRange (off tp (48 * e)) 48 y) :
    InRegions (vblk tp 48 cap) y := by
  obtain ⟨h1, h2⟩ := h.addr he
  have := h.top
  rw [vblk_pos (by omega)]
  refine ⟨_, List.mem_singleton_self _, ?_⟩
  rw [NativeRustcX64.Sym.inRange_iff h2] at hy
  refine (NativeRustcX64.Sym.inRange_iff (by show tp.toNat + 48 * cap ≤ _; omega)).mpr ?_
  show tp.toNat ≤ _ ∧ _ < tp.toNat + 48 * cap
  omega

theorem Room.apart (h : Room n tp cap) (he : e < cap) (he' : e' < cap) (hne : e ≠ e') :
    Apart (off tp (48 * e)) 48 (off tp (48 * e')) 48 := by
  obtain ⟨h1, -⟩ := h.addr he
  obtain ⟨h2, -⟩ := h.addr he'
  unfold Apart
  omega

/-- **An element's bytes** are the buffer's, and no other element's. -/
theorem Room.other (h : Room n tp cap) (he : e < cap) (he' : e' < cap) (hne : e ≠ e') {i : Nat} (hi : i < 48) :
    InRegions (vblk tp 48 cap) (off tp (48 * e) + BitVec.ofNat 64 i) ∧
      ¬ InRange (off tp (48 * e')) 48 (off tp (48 * e) + BitVec.ofNat 64 i) := by
  refine ⟨h.mem he (inRange_base hi), fun hx ↦ ?_⟩
  obtain ⟨h1, h2⟩ := h.addr he
  obtain ⟨h3, h4⟩ := h.addr he'
  have := h.top
  have e1 : (off tp (48 * e) + BitVec.ofNat 64 i).toNat = (off tp (48 * e)).toNat + i :=
    NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)
  rw [NativeRustcX64.Sym.inRange_iff h4, e1] at hx
  omega

theorem Room.opIn1 (h : Room n tp cap) (he : e < cap) : OpIn (vblk tp 48 cap) [(off tp (48 * e), 48)] := by
  refine ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩
  obtain rfl := List.mem_singleton.mp hr
  exact ⟨Nat.succ_pos 47, (h.addr he).2, fun y hy ↦ h.mem he hy⟩

theorem Room.opIn2 (h : Room n tp cap) (he : e < cap) (he' : e' < cap) (hne : e ≠ e') :
    OpIn (vblk tp 48 cap) [(off tp (48 * e), 48), (off tp (48 * e'), 48)] := by
  refine ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨Nat.succ_pos 47, (h.addr he).2, fun y hy ↦ h.mem he hy⟩
    · obtain rfl := List.mem_singleton.mp hr
      exact ⟨Nat.succ_pos 47, (h.addr he').2, fun y hy ↦ h.mem he' hy⟩
  · obtain rfl := List.mem_singleton.mp hr
    exact h.apart he he' hne

/-- **The other elements** in a memory that agrees on the buffer but for element `e`. -/
theorem ArrX.move (h : Room ts.size tp cap) (he : e < cap) (ha : ArrX d tp ts e)
    (hs : ∀ a, InRegions (vblk tp 48 cap) a → ¬ InRange (off tp (48 * e)) 48 a → d'.get? a = d.get? a) :
    ArrX d' tp ts e := fun i hi hne ↦
  term_move (ha i hi hne) fun o ho ↦ by
    obtain ⟨h1, h2⟩ := h.other (by have := h.le; omega) he hne ho
    exact hs _ h1 h2

theorem Arr.move (h : Room ts.size tp cap) (ha : Arr d tp ts)
    (hs : ∀ a, InRegions (vblk tp 48 cap) a → d'.get? a = d.get? a) : Arr d' tp ts := fun i hi ↦
  term_move (ha i hi) fun _ ho ↦ hs _ (h.mem (Nat.lt_of_lt_of_le hi h.le) (inRange_base ho))

theorem Arr.x (ha : Arr d tp ts) (e : Nat) : ArrX d tp ts e := fun i hi _ ↦ ha i hi

/-! ## Conditions -/

theorem cmp_iff [Kraken.Labels] {env : Env} {x y : Sym} {b : Bool} (h : (SBool.cmp .eq .W64 x y).eval env = b) :
    x.eval env = y.eval env ↔ b = true := by
  rw [← h]
  simp only [SBool.eval, CmpOp.apply, low_W64, beq_iff_eq]

theorem neg_eval [Kraken.Labels] {env : Env} {c : SBool} {b : Bool} (h : (SBool.not c).eval env = b) :
    c.eval env = !b := by
  rw [← h]
  simp only [SBool.eval, Bool.not_not]

end

#guard_axioms ArrX.move
#guard_axioms Room.opIn2

end ProverAsm.Bus.X64.LeafFns
