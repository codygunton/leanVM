module

public import ProverAsm.Commit.X64.Absorb.AExit
public import ProverAsm.Commit.X64.Keep.SegComplete
public import ProverAsm.Commit.X64.Keep.SegRound
public import ProverAsm.Commit.X64.Keep.Sink
public import ProverAsm.Commit.X64.Keep.CompleteRep
public import ProverAsm.Heavy

/-!
# The boundary of a sink call after a `lock xadd` of `complete`

Against the model's claim (`absorbStep`), the boundary after a `lock xadd` is `XAt`: the call pinned to the model's
builder after the claim's node and arrive steps, at `cXa`, and the claim's place then. A segment is a round, two of the
model's steps (`round_absorbStep`).

- `xat_of_xadd`: from a `lock xadd` of the group the claim stands at, one step to `XAt` of the round's steps;
- `xat_repMem`: at `XAt` memory represents the model's builder (`repMem_of_mem`).
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Keccak
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle
open ProverAsm.Commit.X64.Complete
open ProverAsm.Commit.X64.Absorb (AbsorbPreW Xa Xn PC)
open ProverAsm.Commit.X64.Finish (AtF)
open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

section
variable [Host] {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder} {np up : BitVec 64}
  {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}
  {m0 : MachineData} {ka kq : Nat}

/-! ## The boundary right after a `lock xadd`, against the model -/

/-- The call `c` with its builders pinned to `B`. -/
abbrev pinned (c : Call) (B : Builder) : Call := { c with pin := (· = B) }

/-- **Right after a `lock xadd`, against the model**: the call `c` of `complete` (placed at `kq`), pinned to the
model's builder `B` after the claim's arrival step, at `cXa` with ghosts `g`, and the claim's place `pc` after
that step: the unit's group (with some fuel) when `B` counts the unit full, else done. -/
def XAt (kq : Nat) (c : Call) (B : Builder) (pc : AbsorbPc) (s : MachineState) : Prop :=
  ∃ g : Nat → BitVec 64, At2 kq c.m0 fsz c.Out c.Hx cXa (pinned c B).PA g s ∧
    ∃ fuel, pc = if B.units (g 24).toNat ((g 33).toNat / (g 31).toNat) = (g 31).toNat then
      .node fuel (g 24).toNat ((g 33).toNat - (g 41).toNat) (g 31).toNat else .done

/-- **The `lock xadd` of a group the model's claim stands at**: from `complete`'s `lock xadd` in the call `c`
pinned to the model's builder `B`, of the group `n` nodes of `L` from `F` (ghosts `20`, `21`, `22`), one
machine step reaches `XAt` of the model's climb and arrival (`round_absorbStep`) from `.node (fuel + 1) L F n`. -/
theorem xat_of_xadd (hpq : Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq) {c : Call}
    {B : Builder} (hpin : c.pin = (· = B)) (hp : PreC c) {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 kq c.m0 fsz c.Out c.Hx cX c.PX g s) {fuel L F n : Nat} (h20 : (g 20).toNat = n)
    (h21 : (g 21).toNat = L) (h22 : (g 22).toNat = F) :
    _root_.step1 Host.exe s (XAt kq c (runAbsorb keccakF1600 2 (.node (fuel + 1) L F n) B).1
      (runAbsorb keccakF1600 2 (.node (fuel + 1) L F n) B).2) := by
  obtain ⟨⟨⟨-, -, fuel', stc, hG, h23, h24, -, hM, -⟩, h31, -, h33, h40, h41, -⟩, -, h38, -, -⟩ := hA.p
  have hB : stc = B := (congrFun hpin stc).mp hG.2.2.2.2.2.2.2.2
  subst hB
  have hshape : stc.numLeaves = c.N ∧ stc.lanes = 4 := by
    obtain ⟨nd, us, he⟩ := hM.1
    rw [Builder.climb_with] at he
    have e1 := congrArg Builder.numLeaves he
    have e2 := congrArg Builder.lanes he
    simp only at e1 e2
    exact ⟨e1, e2.trans (hp.shape.choose_spec).2.2.2⟩
  have hwid : ∀ j, stc.width j = c.N >>> j := fun j => by
    show stc.numLeaves >>> j = _; rw [hshape.1]
  have hw : n ≠ stc.width L := by rw [hwid, ← h20, ← h21]; exact hG.2.2.2.2.2.2.2.1
  have hr := round_absorbStep (fuel := fuel) (F := F) hshape.2 hw
  dsimp only at hr
  simp only [hwid] at hr
  have e : runAbsorb keccakF1600 2 (.node (fuel + 1) L F n) stc =
      absorbStep keccakF1600 (absorbStep keccakF1600 (.node (fuel + 1) L F n) stc).2
        (absorbStep keccakF1600 (.node (fuel + 1) L F n) stc).1 := rfl
  rw [e, hr]
  simp only [h20, h21, h22] at h23 h24 h33 h38
  simp only [h23] at h24 h33 h38
  simp only [h24] at h31
  simp only [h31, h33] at h40 h41
  refine step1_mono (cX_xadd hpq hp hA) fun s' ⟨g', hX, hg⟩ => ⟨g', ?_, fuel, ?_⟩
  · -- the arrival's builders, from the one `B` the call pins
    have hpe : c.arrivePin g = (· = (Call.arriveSt stc L F n (Builder.climbHeight 4 n)
        (L + Builder.climbHeight 4 n) ((F >>> Builder.climbHeight 4 n) /
          min unitNodes (c.N >>> (L + Builder.climbHeight 4 n))) (n >>> Builder.climbHeight 4 n))) := by
      funext b
      apply propext
      show (∃ s0, c.pin s0 ∧ b = Call.arriveSt s0 (g 21).toNat (g 22).toNat (g 20).toNat (g 23).toNat
        (g 24).toNat (g 40).toNat (g 38).toNat) ↔ _
      rw [h20, h21, h22, h23, h24, h40, h38]
      constructor
      · rintro ⟨s0, hs0, rfl⟩
        obtain rfl : s0 = stc := (congrFun hpin s0).mp hs0
        rfl
      · rintro rfl
        exact ⟨stc, (congrFun hpin stc).mpr rfl, rfl⟩
    rw [hpe] at hX
    exact hX
  · simp only [hg 24 (by decide), hg 33 (by decide), hg 31 (by decide), hg 41 (by decide), h24, h33, h31, h41,
      Call.arriveSt, and_self, ↓reduceIte]

/-- **At `XAt` memory represents the model's builder**: from memory that represents the call's builder at its
entry (`RepMem`), the nodes' buffer at `base` and the counters at `uptr`, and `B` holding every node the entry's
builder holds, memory at `XAt` represents `B`, and off the stack and the builder it is the entry's
(`repMem_of_mem`). -/
theorem xat_repMem {c : Call} (hp : PreC c) {B : Builder} {pc : AbsorbPc} {s : MachineState}
    (h : XAt kq c B pc s) {base : BitVec 64} {uptr : Nat → BitVec 64} {d0 : DataMem} (hbase : c.np = base)
    (hups : ∀ j < c.ups.length, c.ups.getD j 0 = uptr j) (hR : RepMem base uptr c.N c.cut d0 c.m0.dmem c.st)
    (hgrow : ∀ j i, (c.st.nodes j i).isSome → (B.nodes j i).isSome) :
    RepMem base uptr c.N c.cut d0 s.data.dmem B ∧
      ∀ a, ¬ scratch c.m0 c.S a → ¬ InBuilder base uptr c.N c.cut a → s.data.dmem.get? a = c.m0.dmem.get? a := by
  obtain ⟨g, hA, -⟩ := h
  obtain ⟨-, -, -, -, -, -, -, -, -, stc, hps, -, hM, hF, -⟩ := hA.p
  obtain rfl : stc = B := hps
  exact repMem_of_mem (c := pinned c stc) (hp.repin _) hbase hups hR hM hF hgrow

end

end

#guard_axioms xat_of_xadd
#guard_axioms xat_repMem

end ProverAsm.Commit.X64.Keep
