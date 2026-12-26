module

public import ProverX64V3Clmul.Hash.Scan

/-!
# hashbrown's `reserve_rehash` copies, x86v3clmul: a leaf at another cut

`Leave`: a step's leaf at another cut; `Leave.go` the step's end, `to54`, `to61` those at the resize's
scan's cuts. `TT_big`, `TT_ge`: the measure's scale.
-/

namespace ProverX64V3Clmul.Hash

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable ProverAsm.Statement.TranscriptTier

@[expose] public section

variable [Host]

/-- At cut `j`. -/
abbrev AtC (k : Nat) {C : Copy} (c : Ctx C) (j : Nat) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k c.m0 frameSize (Out c) (heap c j) (node C j) (fact c j) g st

/-- The ghosts after an edge from cut `j` under `σ`. -/
abbrev gN (k : Nat) (C : Copy) (j : Nat) (σ : List (Nat × Sym)) (g : Nat → BitVec 64) (d : MachineData) :
    Nat → BitVec 64 := gOf σ ((node C j).envAt k g d)

/-- From `st'`, what `Goal` asks from cut `j` at `st`. -/
abbrev End (k : Nat) {C : Copy} (c : Ctx C) (j : Nat) (g : Nat → BitVec 64) (st st' : MachineState) : Prop :=
  Eventually (step1 Host.exe) (fun st' ↦ Q c st' ∨ ∃ j' g', AtC k c j' g' st' ∧
    μ c j' g' st'.data < μ c j g st.data) st'

/-- **A leaf from cut `j` at cut `j'`** under `σ`: its state `S`, its writes in the ranges `lim`, those
in `j`'s windows `ws` in `j'`'s heap. -/
structure Leave (k : Nat) {C : Copy} (c : Ctx C) (j : Nat) (g : Nat → BitVec 64) (st : MachineState)
    (S : SState) (st' : MachineState) (σ : List (Nat × Sym)) (lim : List (Nat × Nat × Nat))
    (ws : List (Nat × Nat)) (j' : Nat) : Prop where
  cA : CutOk C (node C j) ws
  hA : AtC k c j g st
  hm : Match ((node C j).envAt k g st.data) S st'.data
  pc : st'.pc = Host.addrOf (k + (node C j').i)
  ok : eOk σ (node C j) (node C j') S lim = true
  hw : ∀ a, InRegions ((wOf lim ws).map fun q => (g q.1, q.2)) a → heap c j' (gN k C j σ g st.data) a
  hH : ∀ a, heap c j g a → heap c j' (gN k C j σ g st.data) a

end

public section

variable [Host] {k : Nat} {C : Copy} {c : Ctx C} {code : List Directive} {jt : List (Nat × Nat)}
  {g : Nat → BitVec 64} {st st' : MachineState}

/-! ## The cuts' windows -/

theorem cut33 : CutOk C (node C 1) [] := ⟨rfl, rfl, rfl, rfl⟩
theorem cut42 : CutOk C (node C 2) [(21, 16)] := ⟨rfl, rfl, rfl, rfl⟩
theorem cut54 : CutOk C (node C 3) [(31, 16)] := ⟨rfl, rfl, rfl, rfl⟩
theorem cut61 : CutOk C (node C 4) [(31, C.ksz)] := ⟨rfl, rfl, rfl, rfl⟩
theorem cut73 : CutOk C (node C 5) [(31, 16)] := ⟨rfl, rfl, rfl, rfl⟩
theorem cut131 : CutOk C (node C 10) [] := ⟨rfl, rfl, rfl, rfl⟩

/-! ## A leaf at another cut -/

section
variable {j j' : Nat} {S : SState} {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
  {ws : List (Nat × Nat)}

theorem Leave.wr (L : Leave k c j g st S st' σ lim ws j') (ok : C.Ok) :
    Wr c (InRegions ((wOf lim ws).map fun q => (g q.1, q.2))) st.data st'.data :=
  leaf_wr ok L.cA L.hA L.hm L.ok

/-- A leaf writing the frame alone. -/
theorem Leave.fr (L : Leave k c j g st S st' σ lim ws j') (ok : C.Ok) (hl : wOf lim ws = []) :
    Wr c (fun _ => False) st.data st'.data :=
  leaf_fr ok L.cA L.hA L.hm L.ok hl

theorem Leave.kept (L : Leave k c j g st S st' σ lim ws j') (ok : C.Ok) :
    Kept c.m0.dmem st'.data.dmem :=
  L.hA.kept.trans (L.wr ok).kept

/-- **A step's end at another cut.** -/
theorem Leave.go (L : Leave k c j g st S st' σ lim ws j') (ok : C.Ok) {wsB : List (Nat × Nat)}
    (cB : CutOk C (node C j') wsB)
    (hwinB : AllOf (fun q => Win c st'.data (gN k C j σ g st.data q.1) q.2) wsB)
    (happ : PaW (gN k C j σ g st.data) (node C j').ro 5 wsB)
    (hal : AllOf (fun q => q.1.eval ((node C j').envAt k (gN k C j σ g st.data) st'.data) =
      ((node C j').envAt k (gN k C j σ g st.data) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
      (node C j').aliases)
    (hbd : AllOf (fun q => (q.1.eval ((node C j').envAt k (gN k C j σ g st.data) st'.data)).toNat < q.2)
      (node C j').bounds)
    (hP : fact c j' (gN k C j σ g st.data) st'.data)
    (hμ : μ c j' (gN k C j σ g st.data) st'.data < μ c j g st.data) : End k c j g st st' :=
  Hash.go ok L.cA cB L.hA L.hm L.pc L.ok L.hw L.hH hwinB happ hal hbd hP hμ

/-- No window written. -/
theorem no_win {l : List (Nat × Nat)} {a : BitVec 64} {X : Prop} (hl : l = [])
    (h : InRegions (l.map fun q => (g q.1, q.2)) a) : X := by
  subst hl
  obtain ⟨_, h, -⟩ := h
  cases h

/-- **A step's end at the scan's next group** (links' 54). -/
theorem to54 (he : Entry c) (L : Leave k c j g st S st' σ lim ws 3)
    (h31 : gN k C j σ g st.data 31 = BinOp.apply .add .W64 (gN k C j σ g st.data 30) (BitVec.ofNat 64 16))
    (hP : P54 c (gN k C j σ g st.data) st'.data)
    (hμ : μ c 3 (gN k C j σ g st.data) st'.data < μ c j g st.data) : End k c j g st st' := by
  have h0 := mask_ne_of_items he (hP.scan.items hP.left)
  have hle := left_le he.rep hP.scan.left hP.left
  have hW := win_oldBlk he (L.kept he.ok) h0
  have hN := old_blkN he h0
  have h31' : gN k C j σ g st.data 31 = c.ctrl + BitVec.ofNat 64 ((gN k C j σ g st.data 27).toNat + 16) := by
    rw [h31, add64, hP.scan.r10, ← addr_add, ofNat_self]
  refine L.go he.ok cut54 ⟨?_, trivial⟩ ⟨trivial, trivial⟩ ⟨?_, trivial⟩ ⟨align16 ?_, trivial⟩ hP hμ
  · show Win c st'.data (gN k C j σ g st.data 31) 16
    rw [h31']
    exact win_ctrl hW hN (by decide) (by omega)
  · show gN k C j σ g st.data 30 = gN k C j σ g st.data 31 + BitVec.ofInt 64 (-16)
    rw [h31, add64]
    exact alias16 _
  · show (gN k C j σ g st.data 31).toNat % 16 = 0
    rw [h31', hN.ctrlN (by omega)]
    have h1 := he.tab.align
    have h2 := hP.scan.al
    omega

/-- **A step's end at a full bucket left** (links' 61). -/
theorem to61 (he : Entry c) (L : Leave k c j g st S st' σ lim ws 4) {x y : Sym}
    (h31 : gN k C j σ g st.data 31 = (C.keyB x y).eval ((node C j).envAt k g st.data))
    (h27 : gN k C j σ g st.data 27 = x.eval ((node C j).envAt k g st.data))
    (h28 : gN k C j σ g st.data 28 = y.eval ((node C j).envAt k g st.data))
    (h21 : gN k C j σ g st.data 21 = g 21) (hP : P61 c (gN k C j σ g st.data) st'.data)
    (hμ : μ c 4 (gN k C j σ g st.data) st'.data < μ c j g st.data) : End k c j g st st' := by
  obtain ⟨-, hle, -, -, h0, -⟩ := hP.scan.bucket he
  have hW := win_oldBlk he (L.kept he.ok) h0
  have hN := old_blkN he h0
  have hsz := hN.sz
  have h31' : gN k C j σ g st.data 31 =
      HashTable.bucketAt c.ctrl C.esz ((gN k C j σ g st.data 27).toNat + low1 (gN k C j σ g st.data 28)) := by
    rw [h31, keyB_eval he.ok (by rw [← h27, ← h28]; omega), ← h27, ← h28]
    show HashTable.bucketAt (g 21) _ _ = _
    rw [← h21, hP.cp.base.ctrl]
  refine L.go he.ok cut61 ⟨?_, trivial⟩ ⟨trivial, trivial⟩ ⟨?_, trivial⟩ trivial hP hμ
  · show Win c st'.data (gN k C j σ g st.data 31) C.ksz
    rw [h31']
    exact win_bk hW hN hle (he.ok.k2.trans he.ok.e1)
  · refine (keyA_eval he.ok (env := (node C 4).envAt k (gN k C j σ g st.data) st'.data) (x := v 27)
      (y := v 28) (by show (gN k C j σ g st.data 27).toNat + low1 (gN k C j σ g st.data 28) < _; omega)).trans ?_
    show HashTable.bucketAt (gN k C j σ g st.data 21) C.esz _ + _ =
      gN k C j σ g st.data 31 + BitVec.ofInt 64 (C.esz : Int)
    rw [h31', BitVec.ofInt_natCast, hP.cp.base.ctrl]
    rfl

end

/-! ## The measure -/

theorem TT_big : 2 ^ 210 ≤ TT := scale.2

theorem TT_pos : 0 < TT := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) TT_big

/-- Below `2^64` entries' measures are below the scale. -/
theorem scale_ge {n T : Nat} (h : 2 ^ 210 ≤ T) (hn : n < 2 ^ 64) : n * 2 ^ 70 + 2 ^ 69 ≤ T := by
  have : 2 ^ 135 ≤ 2 ^ 210 := Nat.pow_le_pow_right (by decide) (by decide)
  omega

/-- The resize's measures are below a phase's. -/
theorem TT_ge (x : BitVec 64) : x.toNat * 2 ^ 70 + 2 ^ 69 ≤ TT := scale_ge TT_big x.isLt

end

end ProverX64V3Clmul.Hash
