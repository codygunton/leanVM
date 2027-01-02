module

public import ProverAsm.Bus.X64.Table.Prove.Msg.Lin
import ProverAsm.Bus.X64.Table.Jobs.FoldMem
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# A table's first active round: the states of the loop over the groups' right sides, and of the closure's words (1521 to 1641 or 1667)

- `Act`: what the code keeps in the frame from here to the message; `Args`: the arguments of the state's building.
- `LinV`, `RightsAt`: the two `Vec`s of `entries`, the linear part and the groups' right sides.
- `Grps`, `RightAt`, `RightBuf`, `RightFull`, `GrpsDone`: the loop over the groups. `Ent`, `CloW`: the closure of `entries` with its words, the state that the code after it builds on.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Msg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Mle (F192.ofE)
open ProverAsm.Bus.X64.Table.Prove.Bind (recOf bufOf)
open ProverX64V3Clmul.Field.Powers (xr eval_xr)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

open ProverAsm.Bus.X64.Table (SplatsAt)

set_option Elab.async false

@[expose] public section

/-- **What the code keeps to the message** of table `i`'s first active round: what the loop keeps, the registers that it saved, the round's coordinate. -/
structure Act [Host] (c : TCall) (r i : Nat) (xb : List (BitVec 64 × Nat)) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr)
    (m : MachineData) : Prop where
  turn : Turn c r i xb (tabsAt c.a r i d) (msgsAt c.a r i d).2.2 (msgsAt c.a r i d).1.2 σ' lines P d sp bytes pv m
  tau : (tab d i).tau = varAt c.a r + 1
  none : (tab d i).nextMessage = none ∧ (tab d i).state = none
  saved : Saved c r i d m
  coord : FW c m 2480 (F192.ofE (c.a.zeta.getD (varAt c.a r) 0)).c0.toNat ∧ FW c m 2488 (F192.ofE (c.a.zeta.getD (varAt c.a r) 0)).c1.toNat ∧ FW c m 1120 (F192.ofE (c.a.zeta.getD (varAt c.a r) 0)).c1.toNat ∧
    FW c m 1312 (F192.ofE (c.a.zeta.getD (varAt c.a r) 0)).c2.toNat
  r14 : reg m .r14 = recOf P (i + 1)
  r12 : reg m .r12 = off P.tables (tableBytes * 6)

/-- **The arguments**: the slice of the columns, the half of the rows, the slice of the weights. -/
structure Args (c : TCall) (r i : Nat) (P : Ptrs) (d : Driver) (m : MachineData) : Prop where
  cols : FW c m 352 (c.a.bufs.getD i default).slice.toNat ∧ FW c m 96 (tab d i).cols.length
  half : FW c m 1008 (2 ^ varAt c.a r)
  weights : FW c m 1024 P.eqr.1.toNat ∧ FW c m 896 d.eqr.size

/-- **The linear part's `Vec`** (952), in the buffer `q`, and the record's address. -/
structure LinV (c : TCall) (i : Nat) (q : BitVec 64) (P : Ptrs) (d : Driver) (m : MachineData) : Prop where
  vec : FW c m 952 (tab d i).form.lin.length ∧ FW c m 960 q.toNat ∧ FW c m 968 (tab d i).form.lin.length
  record : FW c m 1256 (recOf P i).toNat
  align : q.toNat % 64 = 0
  terms : SplatsAt m.dmem q (tab d i).form.lin

/-- The terms of group `j`. -/
abbrev rightOf (gs : List (Nat × Lin)) (j : Nat) : Lin := (gs.getD j default).2

/-- **The right sides** of the first groups `gs`, in the buffers `rs`: their `Vec`s from `g`. -/
def RightsAt (d : DataMem) (g : BitVec 64) (gs : List (Nat × Lin)) (rs : List (BitVec 64)) : Prop := ∀ j (_ : j < rs.length), WordAt d (off g (24 * j)) 8 (rightOf gs j).length ∧ WordAt d (off g (24 * j + 8)) 8 (rs.getD j 0).toNat ∧
  WordAt d (off g (24 * j + 16)) 8 (rightOf gs j).length ∧ (rs.getD j 0).toNat % 64 = 0 ∧ SplatsAt d (rs.getD j 0) (rightOf gs j)

/-- The blocks of these buffers. -/
def rightBlocks (gs : List (Nat × Lin)) (rs : List (BitVec 64)) : List (BitVec 64 × Nat) := rs.zipIdx.flatMap fun x ↦ someBlock x.1 (256 * (rightOf gs x.2).length)

/-- The blocks of the right sides from number `j` on. -/
def rightsFrom (gs : List (Nat × Lin)) (rs : List (BitVec 64)) (j : Nat) : List (BitVec 64 × Nat) := (rs.zipIdx.drop j).flatMap fun x ↦ someBlock x.1 (256 * (rightOf gs x.2).length)

/-- The blocks of the two `Vec`s: the right sides' `Vec`s at `g`, the linear part at `q`, the right sides. -/
abbrev entBlocks (s : Summand) (g q : BitVec 64) (rs : List (BitVec 64)) : List (BitVec 64 × Nat) := someBlock g (24 * s.groups.length) ++ someBlock q (256 * s.lin.length) ++ rightBlocks s.groups rs

/-- **The shared part** of the loop over the groups, the first right sides built in `rs`; the thread holds `xb` besides. -/
structure Grps [Host] (c : TCall) (r i : Nat) (g q : BitVec 64) (rs : List (BitVec 64)) (xb : List (BitVec 64 × Nat)) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge)
    (bytes : List UInt8) (pv : VecHdr) (m : MachineData) : Prop where
  act : Act c r i (entBlocks (tab d i).form g q rs ++ xb) σ' lines P d sp bytes pv m
  args : Args c r i P d m
  lin : LinV c i q P d m
  rights : RightsAt m.dmem g (tab d i).form.groups rs
  r13 : reg m .r13 = recOf P i

/-- The words of the loop over the groups, and its registers. -/
structure GrpRegs (c : TCall) (i : Nat) (g : BitVec 64) (j : Nat) (P : Ptrs) (d : Driver) (m : MachineData) : Prop where
  lt : j < (tab d i).form.groups.length
  limit : FW c m 32 9223372036854775744
  words : FW c m 160 g.toNat ∧ FW c m 320 (bufOf P i).groups.1.toNat ∧ FW c m 544 (tab d i).form.groups.length
  r15 : reg m .r15 = BitVec.ofNat 64 j
  r8 : reg m .r8 = (bufOf P i).groups.1
  rbx : reg m .rbx = tf c.m0 704

/-- **The head of the loop over the groups** (1543). -/
def RightAt [Host] (c : TCall) (r i : Nat) (g q : BitVec 64) (rs : List (BitVec 64)) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr)
    (m : MachineData) : Prop := Grps c r i g q rs [] σ' lines P d sp bytes pv m ∧ GrpRegs c i g rs.length P d m

/-- **The buffer `p` of the next right side is there** (1588). -/
structure RightBuf [Host] (c : TCall) (r i : Nat) (g q : BitVec 64) (rs : List (BitVec 64)) (p : BitVec 64) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge)
    (bytes : List UInt8) (pv : VecHdr) (m : MachineData) : Prop where
  grps : Grps c r i g q rs (someBlock p (256 * (rightOf (tab d i).form.groups rs.length).length)) σ' lines P d sp bytes pv m
  regs : GrpRegs c i g rs.length P d m
  rax : reg m .rax = p
  len : reg m .rcx = BitVec.ofNat 64 (rightOf (tab d i).form.groups rs.length).length ∧ reg m .r9 = BitVec.ofNat 64 (rightOf (tab d i).form.groups rs.length).length
  r10 : reg m .r10 = ((bufOf P i).rights.getD rs.length default).1
  align : p.toNat % 64 = 0

/-- **It is filled** (1609). -/
structure RightFull [Host] (c : TCall) (r i : Nat) (g q : BitVec 64) (rs : List (BitVec 64)) (p : BitVec 64) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge)
    (bytes : List UInt8) (pv : VecHdr) (m : MachineData) : Prop where
  buf : RightBuf c r i g q rs p σ' lines P d sp bytes pv m
  terms : SplatsAt m.dmem p (rightOf (tab d i).form.groups rs.length)

/-- **All right sides are there** (1625). -/
structure GrpsDone [Host] (c : TCall) (r i : Nat) (g q : BitVec 64) (rs : List (BitVec 64)) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr)
    (m : MachineData) : Prop where
  grps : Grps c r i g q rs [] σ' lines P d sp bytes pv m
  len : rs.length = (tab d i).form.groups.length
  rcx : reg m .rcx = BitVec.ofNat 64 rs.length
  rax : reg m .rax = g
  rbx : reg m .rbx = tf c.m0 704

/-- **The closure's words**: the right sides' `Vec` (448), the closure of `entries` (1488) with the addresses of a byte, the linear part, the `Form` and the right sides; the width (1304). -/
structure CloW (c : TCall) (i : Nat) (g : BitVec 64) (P : Ptrs) (d : Driver) (m : MachineData) : Prop where
  rights : FW c m 448 (tab d i).form.groups.length ∧ FW c m 456 g.toNat ∧ FW c m 464 (tab d i).form.groups.length
  ent : FW c m 1488 (tf c.m0 31).toNat ∧ FW c m 1496 (tf c.m0 952).toNat ∧ FW c m 1504 (off (recOf P i) 56).toNat ∧ FW c m 1512 (tf c.m0 448).toNat
  width : FW c m 1304 (tab d i).form.width

/-- **Both `Vec`s and the closure of `entries` are there**; the thread holds `xb` besides. -/
structure Ent [Host] (c : TCall) (r i : Nat) (g q : BitVec 64) (rs : List (BitVec 64)) (xb : List (BitVec 64 × Nat)) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge)
    (bytes : List UInt8) (pv : VecHdr) (m : MachineData) : Prop where
  act : Act c r i (entBlocks (tab d i).form g q rs ++ xb) σ' lines P d sp bytes pv m
  lin : LinV c i q P d m
  rights : RightsAt m.dmem g (tab d i).form.groups rs
  len : rs.length = (tab d i).form.groups.length
  clo : CloW c i g P d m

/-- **The choice by the number of rows** (1641, 1667). -/
structure Closed [Host] (c : TCall) (r i : Nat) (g q : BitVec 64) (rs : List (BitVec 64)) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge)
    (bytes : List UInt8) (pv : VecHdr) (m : MachineData) : Prop where
  ent : Ent c r i g q rs [] σ' lines P d sp bytes pv m
  args : Args c r i P d m
  r13 : reg m .r13 = off (recOf P i) 56
  rbx : reg m .rbx = tf c.m0 704
  rdi : reg m .rdi = BitVec.ofNat 64 (tab d i).form.width
  rax : reg m .rax = BitVec.ofNat 64 (2 ^ varAt c.a r)

end

public section

/-! ## Memory -/

theorem splats_keep {d d' : DataMem} {p : BitVec 64} {l : Lin} (h : SplatsAt d p l) (hs : Same d d' p (256 * l.length)) : SplatsAt d' p l := fun i hi ↦
  ⟨usize_keep (h i hi).1 (hs.part _ _ (by omega)), x8_keep (h i hi).2 (hs.part _ _ (by omega))⟩

theorem some_same {d d' : DataMem} {q : BitVec 64} {n : Nat} (h : ∀ b ∈ someBlock q n, Same d d' b.1 b.2) : Same d d' q n := by
  by_cases h0 : n = 0
  · subst h0
    exact fun i hi ↦ absurd hi (Nat.not_lt_zero _)
  · exact h (q, n) (by unfold someBlock; rw [ite_eq_right h0]; exact .head _)

theorem right_mem {gs : List (Nat × Lin)} {rs : List (BitVec 64)} {j : Nat} (h : j < rs.length) {b : BitVec 64 × Nat} (hb : b ∈ someBlock (rs.getD j 0) (256 * (rightOf gs j).length)) : b ∈ rightBlocks gs rs :=
  List.mem_flatMap.mpr ⟨(rs[j], j), List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem h), by rw [← List.getElem_eq_getD (h := h)] at hb; exact hb⟩

theorem right_snoc {gs : List (Nat × Lin)} {rs : List (BitVec 64)} {p : BitVec 64} : rightBlocks gs (rs ++ [p]) = rightBlocks gs rs ++ someBlock p (256 * (rightOf gs rs.length).length) := by
  unfold rightBlocks
  rw [List.zipIdx_append, List.flatMap_append]
  simp

theorem rights_all {gs : List (Nat × Lin)} {rs : List (BitVec 64)} : rightBlocks gs rs = rightsFrom gs rs 0 := rfl

theorem rights_next {gs : List (Nat × Lin)} {rs : List (BitVec 64)} {j : Nat} (h : j < rs.length) : rightsFrom gs rs j = someBlock (rs.getD j 0) (256 * (rightOf gs j).length) ++ rightsFrom gs rs (j + 1) := by
  unfold rightsFrom
  rw [List.drop_eq_getElem_cons (by rw [List.length_zipIdx]; exact h), List.flatMap_cons, List.getElem_zipIdx, Nat.zero_add, ← List.getElem_eq_getD (h := h)]

theorem rights_end {gs : List (Nat × Lin)} {rs : List (BitVec 64)} {j : Nat} (h : rs.length ≤ j) : rightsFrom gs rs j = [] := by
  unfold rightsFrom
  rw [List.drop_of_length_le (by rw [List.length_zipIdx]; exact h)]
  rfl

theorem RightsAt.keep {d d' : DataMem} {g : BitVec 64} {gs : List (Nat × Lin)} {rs : List (BitVec 64)} (h : RightsAt d g gs rs) (hg : Same d d' g (24 * rs.length)) (hb : ∀ b ∈ rightBlocks gs rs, Same d d' b.1 b.2) :
    RightsAt d' g gs rs := fun j hj ↦ by
  obtain ⟨a1, a2, a3, a4, a5⟩ := h j hj
  exact ⟨word_same a1 (hg.part _ _ (by omega)), word_same a2 (hg.part _ _ (by omega)), word_same a3 (hg.part _ _ (by omega)), a4, splats_keep a5 (some_same fun b hb' ↦ hb b (right_mem hj hb'))⟩

section
variable [Host] {c : TCall} {k r i : Nat} {g q : BitVec 64} {rs : List (BitVec 64)} {xb xb' : List (BitVec 64 × Nat)} {σ' σ'' : RtState} {lines lines' : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {sp : Sponge}
  {bytes : List UInt8} {pv : VecHdr} {m m' : MachineData} {L : List (Nat × Nat)} {bs : List (BitVec 64 × Nat)}

theorem Ex.act (h : Ex c r i xb σ' lines P d sp bytes pv m) : Act c r i xb σ' lines P d sp bytes pv m := ⟨h.turn, h.tau, h.none, h.saved, h.coord, h.r14, h.r12⟩

theorem Ex.args (h : Ex c r i xb σ' lines P d sp bytes pv m) : Args c r i P d m := ⟨h.cols, h.half, h.weights⟩

/-- **`Act` across a step** that leaves its words, R12 and R14. -/
theorem Act.stay (he : Entry c) (H : HomeC c) (h : Act c r i xb σ' lines P d sp bytes pv m) (s : Stay c L bs m m') (hk : KeptC c (depth c.m0) σ'' lines' (P.blocks c.a.n ++ xb' ++ pv.block 1) m')
    (hb : ∀ b ∈ P.blocks c.a.n ++ pv.block 1, b ∈ bs) (h14 : reg m' .r14 = reg m .r14) (h12 : reg m' .r12 = reg m .r12)
    (hc : (turnClear L && clearAll L [1664, 1672] && clearAll L [224, 384, 392, 480, 488] && clearAll L [2480, 2488, 1120, 1312]) = true := by decide) : Act c r i xb' σ'' lines' P d sp bytes pv m' := by
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
  exact ⟨h.turn.stay he H s hk hb c1 c2, h.tau, h.none, h.saved.stay s c3, ⟨s.word c4 (by decide) h.coord.1, s.word c4 (by decide) h.coord.2.1, s.word c4 (by decide) h.coord.2.2.1, s.word c4 (by decide) h.coord.2.2.2⟩,
    h14.trans h.r14, h12.trans h.r12⟩

omit [Host] in
theorem Args.stay (h : Args c r i P d m) (s : Stay c L bs m m') (hc : clearAll L [352, 96, 1008, 1024, 896] = true := by decide) : Args c r i P d m' :=
  ⟨⟨s.word hc (by decide) h.cols.1, s.word hc (by decide) h.cols.2⟩, s.word hc (by decide) h.half, s.word hc (by decide) h.weights.1, s.word hc (by decide) h.weights.2⟩

omit [Host] in
theorem LinV.stay (h : LinV c i q P d m) (s : Stay c L bs m m') (hb : ∀ b ∈ someBlock q (256 * (tab d i).form.lin.length), b ∈ bs) (hc : clearAll L [952, 960, 968, 1256] = true := by decide) : LinV c i q P d m' :=
  ⟨⟨s.word hc (by decide) h.vec.1, s.word hc (by decide) h.vec.2.1, s.word hc (by decide) h.vec.2.2⟩, s.word hc (by decide) h.record, h.align, splats_keep h.terms (some_same fun b hx ↦ s.blocks.same (hb b hx) le_rfl)⟩

omit [Host] in
theorem CloW.stay (h : CloW c i g P d m) (s : Stay c L bs m m') (hc : clearAll L [448, 456, 464, 1488, 1496, 1504, 1512, 1304] = true := by decide) : CloW c i g P d m' :=
  have w := fun {o v : Nat} (ho : o ∈ [448, 456, 464, 1488, 1496, 1504, 1512, 1304]) (hw : FW c m o v) ↦ s.word hc ho hw
  ⟨⟨w (by decide) h.rights.1, w (by decide) h.rights.2.1, w (by decide) h.rights.2.2⟩, ⟨w (by decide) h.ent.1, w (by decide) h.ent.2.1, w (by decide) h.ent.2.2.1, w (by decide) h.ent.2.2.2⟩, w (by decide) h.width⟩

/-- **`Grps` across a step** that leaves all blocks but perhaps `xb`. -/
theorem Grps.stay (he : Entry c) (H : HomeC c) (h : Grps c r i g q rs xb σ' lines P d sp bytes pv m) (s : Stay c L bs m m') (hk : KeptC c (depth c.m0) σ'' lines' (P.blocks c.a.n ++ (entBlocks (tab d i).form g q rs ++ xb') ++ pv.block 1) m')
    (hb : ∀ b ∈ P.blocks c.a.n ++ pv.block 1, b ∈ bs) (hb' : ∀ b ∈ someBlock q (256 * (tab d i).form.lin.length) ++ rightBlocks (tab d i).form.groups rs, b ∈ bs) (hg : Same m.dmem m'.dmem g (24 * rs.length))
    (h14 : reg m' .r14 = reg m .r14) (h12 : reg m' .r12 = reg m .r12) (h13 : reg m' .r13 = reg m .r13)
    (hc : (turnClear L && clearAll L [1664, 1672] && clearAll L [224, 384, 392, 480, 488] && clearAll L [2480, 2488, 1120, 1312]) = true := by decide) (hc' : clearAll L [352, 96, 1008, 1024, 896] = true := by decide)
    (hc2 : clearAll L [952, 960, 968, 1256] = true := by decide) : Grps c r i g q rs xb' σ'' lines' P d sp bytes pv m' :=
  ⟨h.act.stay he H s hk hb h14 h12 hc, h.args.stay s hc', h.lin.stay s (fun b hx ↦ hb' b (List.mem_append_left _ hx)) hc2, h.rights.keep hg fun b hx ↦ s.blocks.same (hb' b (List.mem_append_right _ hx)) le_rfl, h13.trans h.r13⟩

end

end

#guard_axioms Grps.stay
#guard_axioms right_snoc

end ProverAsm.Bus.X64.Table.Prove.Msg
