module

public import ProverAsm.Bus.X64.Table.Prove.Msg.Grps
import ProverAsm.Bus.X64.Table.Prove.Msg.Splat
import ProverAsm.Bus.X64.Table.Prove.Msg.Join
import ProverAsm.Bus.X64.Table.Prove.Msg.HeldWalk
import ProverAsm.Bus.X64.Table.Prove.Msg.GrpsWalks
import all ProverAsm.Bus.X64.Table.Prove.Msg.GrpsWalks
import ProverAsm.Bus.X64.Table.Jobs.FoldMem
import ProverAsm.Bus.X64.LayoutTables.AddScaled.Model
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# A table's first active round: the loop over the groups' right sides (1521 to 1625)

- `grps_enter`: the buffer of the `Vec`s, unless there is no group.
- `right_alloc`, `right_fill`, `right_done`: a turn of the loop.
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

public section

section
variable [Host] {c : TCall} {k r i Sr : Nat} {g q p : BitVec 64} {rs : List (BitVec 64)} {xb xb' : List (BitVec 64 × Nat)} {σ' σ'' : RtState} {lines lines' : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {sp : Sponge}
  {bytes : List UInt8} {pv : VecHdr} {m m' : MachineData} {L : List (Nat × Nat)} {bs : List (BitVec 64 × Nat)}

omit [Host] in
/-- The calls of `posix_memalign` while the state is built. -/
theorem memalign_sites : ∀ i ∈ [1567, 1661, 1690, 1813, 1929], ((callsIn tableCode 0 tableCode.length).contains (i, some "posix_memalign@GOTPCREL")) = true := by set_option maxRecDepth 100000 in decide +kernel

omit [Host] in
theorem grps_malloc : ((callsIn tableCode 0 tableCode.length).contains (1536, some "malloc@GOTPCREL")) = true := by set_option maxRecDepth 100000 in decide +kernel

omit [Host] in
/-- A word's size in bytes, 24 for each of `n` `Vec`s. -/
theorem bytes24 {n : Nat} : BinOp.add.apply .W64 (BinOp.mul.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 8)) (BinOp.mul.apply .W64 (BinOp.mul.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) = BitVec.ofNat 64 (24 * n) := by
  rw [add64, mul64, mul64, ← BitVec.ofNat_mul, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, show n * 8 + n * 8 * 2 = 24 * n by omega]

/-- **The groups are few, and their right sides short**: both lie in held blocks. -/
theorem Turn.grp_small (H : HomeC c) {ts : List Table} {w q : E} (h : Turn c r i xb ts w q σ' lines P d sp bytes pv m) : (ts.getD i default).form.groups.length < 2 ^ 51 ∧
    ∀ j < (ts.getD i default).form.groups.length, ((bufOf P i).groups.1, 32 * (bufOf P i).groups.2) ∈ (bufOf P i).blocks ∧ 32 * j + 32 ≤ 32 * (bufOf P i).groups.2 ∧ (rightOf (ts.getD i default).form.groups j).length < 2 ^ 51 ∧
      (rightOf (ts.getD i default).form.groups j).length ≤ ((bufOf P i).rights.getD j default).2 ∧
      (0 < (rightOf (ts.getD i default).form.groups j).length → (((bufOf P i).rights.getD j default).1, 32 * ((bufOf P i).rights.getD j default).2) ∈ (bufOf P i).blocks) := by
  have hT := h.table.1
  have hib : i < P.bufs.length := h.table.2.symm ▸ h.lt
  have lim := fun {b : BitVec 64 × Nat} (hb : b ∈ (bufOf P i).blocks) ↦ (own_live (h.keptC H) (bufs_mem (c := c) (xb := xb) (pv := pv) hib hb)).2.2.2.1
  have hle := hT.form.groups.1.le
  have hg : 0 < (ts.getD i default).form.groups.length → ((bufOf P i).groups.1, 32 * (bufOf P i).groups.2) ∈ (bufOf P i).blocks := fun h0 ↦
    List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_right _ (.head _)), by simp only [decide_eq_true_eq]; omega⟩
  refine ⟨?_, fun j hj ↦ ?_⟩
  · by_cases h0 : 0 < (ts.getD i default).form.groups.length
    · have := lim (hg h0)
      simp only at this
      omega
    · omega
  obtain ⟨-, a2, -⟩ := hT.form.rights j hj
  have a2 := a2.le
  rw [List.getElem_eq_getD default] at a2
  have a2 : (rightOf (ts.getD i default).form.groups j).length ≤ ((bufOf P i).rights.getD j default).2 := a2
  have hm : 0 < (rightOf (ts.getD i default).form.groups j).length → (((bufOf P i).rights.getD j default).1, 32 * ((bufOf P i).rights.getD j default).2) ∈ (bufOf P i).blocks := fun h0 ↦ by
    have hjr : j < (bufOf P i).rights.length := hT.form.groups.2 ▸ hj
    refine List.mem_filter.mpr ⟨List.mem_append_left _ (List.mem_append_left _ (.tail _ (List.mem_map.mpr ⟨_, ?_, rfl⟩))), by simp only [decide_eq_true_eq]; omega⟩
    rw [← List.getElem_eq_getD (h := hjr)]
    exact List.getElem_mem _
  refine ⟨hg (by omega), by omega, ?_, a2, hm⟩
  by_cases h0 : 0 < (rightOf (ts.getD i default).form.groups j).length
  · have := lim (hm h0)
    simp only at this
    omega
  · omega

/-- **The buffer of the right sides' `Vec`s.** -/
theorem grps_enter (he : Entry c) (hp : Placed tableCode k) (hmal : MallocSpec c.rt Sr) (hSr : Sr + 3840 + 112 ≤ c.S) :
    Stretch k 1521 (LinDone c r i q σ' lines P d sp bytes pv) fun st ↦ At k 1543 (fun m ↦ ∃ σ'' g, RightAt c r i g q [] σ'' lines P d sp bytes pv m) st ∨ At k 1625 (fun m ↦ ∃ σ'' g, GrpsDone c r i g q [] σ'' lines P d sp bytes pv m) st := by
  intro m h
  have H : HomeC c := he.home (by omega)
  have h0 := h.ex.turn
  have hk := h0.keptC H
  have hi := h0.lt
  have h6 := (he.sizes h0.words.lt.le h0.run).1
  obtain ⟨b1, -⟩ := h0.grp_small H
  obtain ⟨-, b2, -⟩ := h0.lin_small H
  have hT := h0.table.1
  have eT : (tabsAt c.a r i d).getD i default = tab d i := tabsAt_get (h6.symm ▸ hi)
  rw [eT] at b1 b2 hT
  have hsm : "malloc" ∈ runtimeSyms := by decide +kernel
  let n := (tab d i).form.lin.length
  let u := (tab d i).form.groups.length
  let vs : List (BitVec 64) := [recOf P i, q, BitVec.ofNat 64 n, (bufOf P i).groups.1, BitVec.ofNat 64 u, gotAddr "malloc"]
  have hrs : grpsT.regions (gh c vs) = frameReg c.m0 :: [(recOf P i, 224), (gotAddr "malloc", 8)] := rfl
  obtain ⟨⟨cap, v1, v2, v3, -⟩, -⟩ := hT.form.groups.1
  rw [off_off, off_off] at v2 v3
  have hsub : ∀ b ∈ P.blocks c.a.n ++ pv.block 1, b ∈ P.blocks c.a.n ++ someBlock q (256 * n) ++ pv.block 1 := fun b hb ↦ (List.mem_append.mp hb).elim (fun hb ↦ List.mem_append_left _ (List.mem_append_left _ hb)) (List.mem_append_right _)
  have hsub' : ∀ b ∈ someBlock q (256 * n), b ∈ P.blocks c.a.n ++ someBlock q (256 * n) ++ pv.block 1 := fun b hb ↦ List.mem_append_left _ (List.mem_append_right _ hb)
  let L1 : List (Nat × Nat) := [(952, 976), (1256, 1264), (320, 328), (544, 552)]
  refine table_walk (st := ⟨m, _⟩) H hk h0.body.rbp hp wGrps hrs ⟨(h0.rec_seen H).1, got_seen H hk hsm, trivial⟩ ⟨⟨.inl (by decide), trivial⟩, trivial, trivial⟩ rfl rfl
    ⟨h.rbx.trans (add_ofInt_zero _).symm, h.r13.trans (add_ofInt_zero _).symm, h.rax, h.len.1, h.len.2, trivial⟩
    ⟨.of (ProverAsm.Bus.X64.wordAt_of_usizeAt v2) rfl, .ofNat (ProverAsm.Bus.X64.wordAt_of_usizeAt v3), ?_, trivial⟩ ⟨rfl, trivial⟩ trivial (fun _ h ↦ by cases h) (bs := []) rfl rfl ⟨trivial, rfl, trivial⟩ (Reaches.refl _)
    ⟨⟨8, L1, depth c.m0, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩, ⟨0, L1, depth c.m0 + 8, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩, trivial⟩
  · show ByteWord m.dmem (gotAddr "malloc" + BitVec.ofNat 64 0) 8 _
    rw [BitVec.add_zero]
    exact got_label hk hsm
  all_goals
    have tw := fun {o v} (hx : hasWord grpsT _ 0 (o + 8) v = true) ↦ tmpl_word H hrs hl1 (o := o) (v := v) hx
    have tn := fun {o a v} (hx : hasWord grpsT _ 0 (o + 8) v = true) (hv : v.eval _ = BitVec.ofNat 64 a) (ha : a < 2 ^ 64) ↦ (by have := tw hx; rwa [hv, ofNat_word ha] at this : FW c st1.data o a)
    have rg := fun {q v} (hx : SState.reg _ q = some v) ↦ tmpl_reg hl1 hx
    have e14 : reg st1.data .r14 = reg m .r14 := rg (v := .reg .r14) (by decide +kernel)
    have e12 : reg st1.data .r12 = reg m .r12 := rg (v := .reg .r12) (by decide +kernel)
    have e13 : reg st1.data .r13 = recOf P i := (rg (v := .ptr 1 0) (by decide +kernel)).trans (add_ofInt_zero _)
    have hrec : FW c st1.data 1256 (recOf P i).toNat := by
      have := tw (o := 1256) (v := .ptr 1 0) (by decide +kernel)
      rwa [show (Sym.ptr 1 0).eval _ = recOf P i from add_ofInt_zero _] at this
    have hlin : LinV c i q P d st1.data := ⟨⟨tn (o := 952) (v := .var 21) (by decide +kernel) rfl (by omega), tw (o := 960) (v := .var 20) (by decide +kernel), tn (o := 968) (v := .var 21) (by decide +kernel) rfl (by omega)⟩, hrec, h.align,
      splats_keep h.terms (some_same fun b hx ↦ s1.blocks.same (hsub' b hx) le_rfl)⟩
    have hlm : FW c st1.data 32 9223372036854775744 := s1.word (os := [32]) (by decide) (by decide) h.ex.limit
    have ec := hl1.2.1.1
  -- No group.
  · change CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BitVec.ofNat 64 u) (BitVec.ofNat 64 u)) (BitVec.ofNat 64 0) = true at ec
    rw [zero64, decide_eq_true_eq] at ec
    have hu0 : u = 0 := by
      have := congrArg BitVec.toNat ec
      rwa [ofNat_word (show u < 2 ^ 64 by omega)] at this
    have eb : entBlocks (tab d i).form 8#64 q [] ++ [] = someBlock q (256 * n) := by
      show (someBlock _ (24 * u) ++ _ ++ []) ++ [] = _
      rw [hu0, List.append_nil, List.append_nil]
      rfl
    exact .done _ (.inl (.inr ⟨hl1.2.2, σ', 8#64, ⟨h.ex.act.stay he H s1 (by rw [eb]; exact k1) hsub e14 e12, h.ex.args.stay s1, hlin, fun j hj ↦ absurd hj (Nat.not_lt_zero _), e13⟩, hu0.symm,
      (rg (q := .rcx) (v := .var 23) (by decide +kernel)).trans (by show BitVec.ofNat 64 u = _; rw [hu0]; rfl), rg (q := .rax) (v := .lit 8) (by decide +kernel), (rg (q := .rbx) (v := .ptr 0 712) (by decide +kernel)).trans (frame_ptr (k := k) (st := ⟨m, Host.addrOf (k + 1521)⟩) H hrs 704)⟩))
  -- The buffer.
  change CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BitVec.ofNat 64 u) (BitVec.ofNat 64 u)) (BitVec.ofNat 64 0) = false at ec
  rw [zero64, decide_eq_false_iff_not] at ec
  have hu0 : 0 < u := Nat.pos_of_ne_zero fun e ↦ ec (by rw [e]; rfl)
  have hdi : (reg st1.data .rdi).toNat = 24 * u := by
    rw [show reg st1.data .rdi = _ from rg (q := .rdi) (v := .bin .add .W64 (.bin .mul .W64 (.var 23) (.lit 8)) (.bin .mul .W64 (.bin .mul .W64 (.var 23) (.lit 8)) (.lit 2))) (by decide +kernel)]
    exact (congrArg BitVec.toNat bytes24).trans (ofNat_word (by omega))
  have w320 : FW c st1.data 320 (bufOf P i).groups.1.toNat := tw (o := 320) (v := .var 22) (by decide +kernel)
  have w544 : FW c st1.data 544 u := tn (o := 544) (v := .var 23) (by decide +kernel) rfl (by omega)
  refine malloc_step (n := 24 * u) H hmal hSr k1 hl1.2.2.1 hdi (by omega) r1 fun st2 σ2 own2 hown k2 a2 ↦ ?_
  have s2 : Stay c [] (P.blocks c.a.n ++ someBlock q (256 * n) ++ pv.block 1) st1.data st2.data := .after a2
  let vs2 : List (BitVec 64) := [0, reg st2.data .rax, 0, (bufOf P i).groups.1]
  have hrs2 : grpsBackT.regions (gh c vs2) = frameReg c.m0 :: [] := rfl
  have s12 := s1.trans s2 fun _ h ↦ h
  refine table_walk H k2 (s12.rbp.trans h0.body.rbp) hp wGrpsBack hrs2 trivial trivial (a2.pc.trans hl1.2.2.2) rfl ⟨rfl, trivial⟩ ⟨frame_in H hrs2 (.of (s2.word (os := [320]) (by decide) (by decide) w320) rfl), trivial⟩ trivial trivial
    (fun _ h ↦ by cases h) (bs := []) rfl rfl ⟨rfl, trivial, trivial⟩ (Reaches.refl _)
    ⟨⟨0, [(160, 168)], depth c.m0 + 8, by decide +kernel, by omega, fun st3 hl3 r3 k3 s3 ↦ ?_⟩, ⟨8, [(160, 168)], depth c.m0, by decide +kernel, by omega, fun st3 hl3 r3 k3 s3 ↦ ?_⟩, trivial⟩
  · have e := hl3.2.1.1
    change CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (reg st2.data .rax) (reg st2.data .rax)) (BitVec.ofNat 64 0) = true at e
    rw [zero64, decide_eq_true_eq] at e
    refine .done _ (.inr (refused_of grps_malloc rfl (refused_raw hl3.2.2.1 ?_ (hown.resolve_right fun h ↦ h.1 e).2.2) (hl1.2.2.2 ▸ a2.answered (· = 0) e st3 r3)))
    rw [show reg st3.data .rdi = BitVec.ofNat 64 8 from tmpl_reg hl3 (show wGrpsBack.S0.reg .rdi = some (.lit 8) by decide +kernel)]
    decide
  have e := hl3.2.1.1
  change CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (reg st2.data .rax) (reg st2.data .rax)) (BitVec.ofNat 64 0) = false at e
  rw [zero64, decide_eq_false_iff_not] at e
  obtain ⟨hax, -⟩ | ⟨-, -, rfl⟩ := hown
  · exact absurd hax e
  have rg3 := fun {q v} (hx : SState.reg _ q = some v) ↦ tmpl_reg hl3 hx
  have s3' := s3.sub (bs' := P.blocks c.a.n ++ someBlock q (256 * n) ++ pv.block 1) fun _ h ↦ List.mem_cons_of_mem _ h
  have s23 := s2.trans s3' fun _ h ↦ h
  have s := s1.trans s23 fun _ h ↦ h
  have rr := fun {q : Reg64} (hc : calleeSaved q = true) (hx : wGrpsBack.S1.reg q = some (.reg q)) ↦ (rg3 hx).trans (a2.regs q hc)
  have eb : (reg st2.data .rax, 24 * u) :: (P.blocks c.a.n ++ someBlock q (256 * n) ++ pv.block 1) = someBlock (reg st2.data .rax) (24 * u) ++ (P.blocks c.a.n ++ someBlock q (256 * n) ++ pv.block 1) := by
    rw [show someBlock (reg st2.data .rax) (24 * u) = [(reg st2.data .rax, 24 * u)] from ite_eq_right (by omega)]
    rfl
  have hpm : (P.blocks c.a.n ++ (entBlocks (tab d i).form (reg st2.data .rax) q [] ++ []) ++ pv.block 1).Perm ((reg st2.data .rax, 24 * u) :: (P.blocks c.a.n ++ someBlock q (256 * n) ++ pv.block 1)) := by
    rw [eb]
    show (P.blocks c.a.n ++ ((someBlock (reg st2.data .rax) (24 * u) ++ someBlock q (256 * n) ++ []) ++ []) ++ pv.block 1).Perm _
    rw [List.append_nil, List.append_nil]
    simp only [← List.append_assoc]
    exact ((List.perm_append_comm.append_right _).append_right _)
  exact .done _ (.inl (.inl ⟨hl3.2.2, σ2, reg st2.data .rax, ⟨h.ex.act.stay he H s (k3.perm hpm) hsub ((rr rfl (by decide +kernel)).trans e14) ((rr rfl (by decide +kernel)).trans e12), h.ex.args.stay s, hlin.stay s23 hsub',
      fun j hj ↦ absurd hj (Nat.not_lt_zero _), (rr rfl (by decide +kernel)).trans e13⟩,
    ⟨hu0, s23.word (os := [32]) (by decide) (by decide) hlm, ⟨tmpl_word H hrs2 hl3 (o := 160) (v := .var 20) (by decide +kernel), s23.word (os := [320]) (by decide) (by decide) w320, s23.word (os := [544]) (by decide) (by decide) w544⟩,
      rg3 (v := .lit 0) (by decide +kernel), rg3 (v := .var 22) (by decide +kernel), (rg3 (q := .rbx) (v := .ptr 0 712) (by decide +kernel)).trans (frame_ptr (k := k) (st := st2) H hrs2 704)⟩⟩))

omit [Host] in
/-- The test that the size of a right side's buffer is one of an allocation. -/
theorem size_test' {n : Nat} (hn : n < 2 ^ 51) (x : BitVec 64) : CmpOp.eq.apply .W8 (BinOp.or.apply .W8
    (BinOp.merge.apply .W8 x (if (!CmpOp.ult.apply .W64 (BinOp.shl.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 9223372036854775744) &&
      !CmpOp.eq.apply .W64 (BinOp.shl.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 9223372036854775744)) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
    (BinOp.merge.apply .W8 (BitVec.ofNat 64 72057594037927935) (if (!CmpOp.ult.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 72057594037927935) &&
      !CmpOp.eq.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 72057594037927935)) = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))) (BitVec.ofNat 64 0) = true := by
  have a : CmpOp.ult.apply .W64 (BinOp.shl.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 9223372036854775744) = true := by
    rw [bytes256, ult64, ofNat_word (by omega), ofNat_word (by decide), decide_eq_true_eq]
    omega
  have b : CmpOp.ult.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 72057594037927935) = true := by
    rw [ult64, ofNat_word (by omega), ofNat_word (by decide), decide_eq_true_eq]
    omega
  simp only [a, b, Bool.not_true, Bool.false_and]
  have e : ∀ y : BitVec 64, BitVec.setWidth 8 (BinOp.merge.apply .W8 y 0#64) = 0#8 := fun y ↦ ProverAsm.Bus.X64.LayoutTables.AddScaled.low_replaceLow .W8 y 0#8
  show (BitVec.setWidth 8 (BitVec.setWidth 64 (BitVec.setWidth 8 (BinOp.merge.apply .W8 x 0#64) ||| BitVec.setWidth 8 (BinOp.merge.apply .W8 72057594037927935#64 0#64))) == BitVec.setWidth 8 0#64) = true
  rw [e, e]
  rfl

/-- **The buffer of the next right side.** -/
theorem right_alloc (he : Entry c) (hp : Placed tableCode k) (hpm : PosixMemalignSpec c.rt Sr) (hSr : Sr + 3840 + 112 ≤ c.S) :
    Stretch k 1543 (RightAt c r i g q rs σ' lines P d sp bytes pv) (At k 1588 fun m ↦ ∃ σ'' p, RightBuf c r i g q rs p σ'' lines P d sp bytes pv m) := by
  intro m ⟨h, hR⟩
  have H : HomeC c := he.home (by omega)
  have h0 := h.act.turn
  have hk := h0.keptC H
  have hi := h0.lt
  have h6 := (he.sizes h0.words.lt.le h0.run).1
  have hT := h0.table.1
  have eT : (tabsAt c.a r i d).getD i default = tab d i := tabsAt_get (h6.symm ▸ hi)
  have hG := (h0.grp_small H)
  rw [eT] at hG hT
  have hsm : "posix_memalign" ∈ runtimeSyms := by decide +kernel
  let j := rs.length
  obtain ⟨c1, c2, b1, -, -⟩ := hG.2 j hR.lt
  have hju := hG.1
  have hj := hR.lt
  let n := (rightOf (tab d i).form.groups j).length
  obtain ⟨-, ⟨⟨cap, v1, v2, v3, -⟩, -⟩, -⟩ := hT.form.rights j hR.lt
  rw [off_off] at v2 v3
  rw [List.getElem_eq_getD default] at v3
  have v2' : UsizeAt m.dmem (off (off (bufOf P i).groups.1 (32 * j)) 16) ((bufOf P i).rights.getD j default).1.toNat := by rwa [off_off]
  have v3' : UsizeAt m.dmem (off (off (bufOf P i).groups.1 (32 * j)) 24) n := by rwa [off_off]
  let own := P.blocks c.a.n ++ (entBlocks (tab d i).form g q rs ++ []) ++ pv.block 1
  have hsub : ∀ b ∈ P.blocks c.a.n ++ pv.block 1, b ∈ own := fun b hb ↦ (List.mem_append.mp hb).elim (fun hb ↦ List.mem_append_left _ (List.mem_append_left _ hb)) (List.mem_append_right _)
  have hent : ∀ b ∈ entBlocks (tab d i).form g q rs, b ∈ own := fun b hb ↦ List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hb))
  have hsub' : ∀ b ∈ someBlock q (256 * (tab d i).form.lin.length) ++ rightBlocks (tab d i).form.groups rs, b ∈ own := fun b hb ↦
    hent b ((List.mem_append.mp hb).elim (fun hb ↦ List.mem_append_left _ (List.mem_append_right _ hb)) (List.mem_append_right _))
  have gsame : ∀ {d1 d2 : DataMem}, OwnSame own d1 d2 → Same d1 d2 g (24 * rs.length) := fun hs ↦
    (some_same (n := 24 * (tab d i).form.groups.length) fun b hx ↦ hs.same (hent b (List.mem_append_left _ (List.mem_append_left _ hx))) le_rfl).head (by omega)
  let vs : List (BitVec 64) := [off (bufOf P i).groups.1 (32 * j), gotAddr "posix_memalign", BitVec.ofNat 64 j, (bufOf P i).groups.1, ((bufOf P i).rights.getD j default).1, BitVec.ofNat 64 n]
  have hrs : rightT.regions (gh c vs) = frameReg c.m0 :: [(off (bufOf P i).groups.1 (32 * j), 32), (gotAddr "posix_memalign", 8)] := rfl
  have hgs := (own_seen H hk (bufs_mem (c := c) (xb := entBlocks (tab d i).form g q rs ++ []) (pv := pv) (h0.table.2.symm ▸ hi) c1)).part (o := 32 * j) (k := 32) (by simp only; omega) (by decide)
  have f704 := frame_ptr (k := k) (st := ⟨m, Host.addrOf (k + 1543)⟩) H hrs 704
  refine table_walk (st := ⟨m, _⟩) H hk h0.body.rbp hp wRight hrs ⟨hgs, got_seen H hk hsm, trivial⟩ ⟨⟨.inl (by decide), trivial⟩, trivial, trivial⟩ rfl rfl
    ⟨hR.r15, hR.r8, hR.rbx.trans f704.symm, trivial⟩
    ⟨.of (ProverAsm.Bus.X64.wordAt_of_usizeAt v2') rfl, .ofNat (ProverAsm.Bus.X64.wordAt_of_usizeAt v3'), frame_in H hrs (.ofNat hR.limit), ?_, trivial⟩ ⟨rfl, trivial⟩ ⟨?_, trivial⟩ (fun _ h ↦ by cases h) (bs := []) rfl rfl
    ⟨trivial, trivial, rfl, trivial⟩ (Reaches.refl _)
    ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩, ⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩,
      ⟨0, [(1088, 1096), (704, 712), (1440, 1448)], depth c.m0 + 8, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩, trivial⟩
  · show ByteWord m.dmem (gotAddr "posix_memalign" + BitVec.ofNat 64 0) 8 _
    rw [BitVec.add_zero]
    exact got_label hk hsm
  · show BinOp.add.apply .W64 (bufOf P i).groups.1 (BinOp.shl.apply .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 5)) = off (bufOf P i).groups.1 (32 * j) + BitVec.ofInt 64 0
    rw [add_ofInt_zero, add64, shl64 _ (by decide), off]
    refine congrArg (_ + ·) ?_
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  -- The size is one of an allocation.
  · exact absurd ((congrArg (!·) (size_test' b1 _)).symm.trans hl1.2.1.1) (by decide)
  all_goals
    have rg := fun {q v} (hx : SState.reg _ q = some v) ↦ tmpl_reg hl1 hx
    have ec := hl1.2.1.1
    have e14 : reg st1.data .r14 = reg m .r14 := rg (v := .reg .r14) (by decide +kernel)
    have e12 : reg st1.data .r12 = reg m .r12 := rg (v := .reg .r12) (by decide +kernel)
    have e13 : reg st1.data .r13 = reg m .r13 := rg (v := .reg .r13) (by decide +kernel)
    have e15 : reg st1.data .r15 = BitVec.ofNat 64 j := rg (v := .var 21) (by decide +kernel)
    have w := fun {o v : Nat} (ho : o ∈ [32, 160, 320, 544]) (hw : FW c m o v) ↦ s1.word (os := [32, 160, 320, 544]) (by decide) ho hw
  -- No term.
  · change CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BinOp.shl.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 8)) (BinOp.shl.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 8))) (BitVec.ofNat 64 0) = true at ec
    rw [zero64, bytes256, decide_eq_true_eq] at ec
    have hn0 : n = 0 := by
      have := congrArg BitVec.toNat ec
      rw [ofNat_word (show 256 * n < 2 ^ 64 by omega)] at this
      have : 256 * n = 0 := this
      omega
    have e0 : someBlock 64#64 (256 * n) = [] := by rw [hn0]; rfl
    exact .done _ (.inl ⟨hl1.2.2, σ', 64#64, h.stay he H s1 (by rw [e0]; exact k1) hsub hsub' (gsame s1.blocks) e14 e12 e13,
      ⟨hj, w (by decide) hR.limit, ⟨w (by decide) hR.words.1, w (by decide) hR.words.2.1, w (by decide) hR.words.2.2⟩, e15, rg (v := .var 22) (by decide +kernel), (rg (v := .ptr 0 712) (by decide +kernel)).trans f704⟩,
      rg (v := .lit 64) (by decide +kernel), ⟨(rg (q := .rcx) (v := .lit 0) (by decide +kernel)).trans (by show _ = BitVec.ofNat 64 n; rw [hn0]; rfl), rg (v := .var 24) (by decide +kernel)⟩, rg (v := .var 23) (by decide +kernel), by decide⟩)
  -- The buffer.
  change CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BinOp.shl.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 8)) (BinOp.shl.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 8))) (BitVec.ofNat 64 0) = false at ec
  rw [zero64, bytes256, decide_eq_false_iff_not] at ec
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun e ↦ ec (by rw [e]; rfl)
  have tw := fun {o v} (hx : hasWord rightT _ 0 (o + 8) v = true) ↦ tmpl_word H hrs hl1 (o := o) (v := v) hx
  have hdx : (reg st1.data .rdx).toNat = 256 * n := by
    rw [show reg st1.data .rdx = _ from rg (q := .rdx) (v := .bin .shl .W64 (.var 24) (.lit 8)) (by decide +kernel)]
    exact (congrArg BitVec.toNat bytes256).trans (ofNat_word (by omega))
  have w1440 : FW c st1.data 1440 ((bufOf P i).rights.getD j default).1.toNat := tw (o := 1440) (v := .var 23) (by decide +kernel)
  have w704 : FW c st1.data 704 0 := tw (o := 704) (v := .lit 0) (by decide +kernel)
  have w1088 : FW c st1.data 1088 (BitVec.ofNat 64 (256 * n)).toNat := bytes256 ▸ tw (o := 1088) (v := .bin .shl .W64 (.var 24) (.lit 8)) (by decide +kernel)
  have hbx : reg st1.data .rbx = BitVec.ofNat 64 n := rg (v := .var 24) (by decide +kernel)
  have hbp1 : reg st1.data .rbp = rspOf c.m0 - 8#64 := s1.rbp.trans h0.body.rbp
  -- Back from the call.
  have back : ∀ (st2 : MachineState) (σ2 : RtState) (own2 : List (BitVec 64 × Nat)) (L : List (Nat × Nat)) (v : BitVec 64), KeptC c (depth c.m0) σ2 lines own2 st2.data → After c.m0 (ownWrites c) ⟨m, Host.addrOf (k + 1543)⟩ st1 "posix_memalign" L own st2 →
      (L = [] ∨ L = [(704, 712)]) → FW c st2.data 704 v.toNat → (∀ b ∈ own, b ∈ own2) → ((reg st2.data .rax).setWidth 32 = 0 → v ≠ 0 ∧ v.toNat % 64 = 0 ∧ (P.blocks c.a.n ++ (entBlocks (tab d i).form g q rs ++ someBlock v (256 * n)) ++ pv.block 1).Perm own2) →
      ((reg st2.data .rax).setWidth 32 ≠ 0 → Host.refuses) →
      Eventually (step1 Host.exe) (fun st ↦ At k 1588 (fun m ↦ ∃ σ'' p, RightBuf c r i g q rs p σ'' lines P d sp bytes pv m) st ∨ TableRefused k ⟨m, Host.addrOf (k + 1543)⟩ st) st2 := by
    intro st2 σ2 own2 L v k2 a2 hL x1 ho hv hn2
    have s2 : Stay c [(704, 712)] own st1.data st2.data := (Stay.after a2).more fun r hr ↦ by rcases hL with rfl | rfl <;> [cases hr; exact hr]
    let vs2 : List (BitVec 64) := [0, reg st2.data .rax, v, BitVec.ofNat 64 n, (bufOf P i).groups.1, ((bufOf P i).rights.getD j default).1, BitVec.ofNat 64 (256 * n)]
    have hrs2 : rightBackT.regions (gh c vs2) = frameReg c.m0 :: [] := rfl
    have y := fun {o v : Nat} (ho : o ∈ [1440, 1088, 32, 160, 320, 544]) (hw : FW c st1.data o v) ↦ s2.word (os := [1440, 1088, 32, 160, 320, 544]) (by decide) ho hw
    refine table_walk H k2 (s2.rbp.trans hbp1) hp wRightBack hrs2 trivial trivial (a2.pc.trans hl1.2.2.2) rfl ⟨rfl, (a2.regs .rbx rfl).trans hbx, trivial⟩
      ⟨frame_in H hrs2 (.of x1 rfl), frame_in H hrs2 (.of (y (by decide) (w (by decide) hR.words.2.1)) rfl), frame_in H hrs2 (.of (y (by decide) w1440) rfl), frame_in H hrs2 (.of (y (by decide) w1088) rfl), trivial⟩ trivial trivial (fun _ h ↦ by cases h) (bs := []) rfl rfl
      ⟨rfl, rfl, trivial, trivial⟩ (Reaches.refl _) ⟨⟨0, [], depth c.m0 + 8, by decide +kernel, by omega, fun st3 hl3 r3 k3 s3 ↦ ?_⟩, ⟨0, [], depth c.m0 + 8, by decide +kernel, by omega, fun st3 hl3 r3 k3 s3 ↦ ?_⟩,
        ⟨8, [], depth c.m0, by decide +kernel, by omega, fun st3 hl3 r3 k3 s3 ↦ ?_⟩, trivial⟩
    · have e := hl3.2.1.1
      change (!CmpOp.eq.apply .W32 (BinOp.and.apply .W32 (reg st2.data .rax) (reg st2.data .rax)) (BitVec.ofNat 64 0)) = true at e
      rw [zero32, Bool.not_eq_true', decide_eq_false_iff_not] at e
      refine .done _ (.inr (refused_of (memalign_sites 1567 (by decide)) rfl (refused_raw hl3.2.2.1 ?_ (hn2 e)) (hl1.2.2.2 ▸ a2.answered (fun v ↦ v.setWidth 32 ≠ 0) e st3 r3)))
      rw [show reg st3.data .rdi = BitVec.ofNat 64 64 from tmpl_reg hl3 (show wRightBack.S0.reg .rdi = some (.lit 64) by decide +kernel)]
      decide
    all_goals
      have e := hl3.2.1.2.1
      change (!CmpOp.eq.apply .W32 (BinOp.and.apply .W32 (reg st2.data .rax) (reg st2.data .rax)) (BitVec.ofNat 64 0)) = false at e
      rw [zero32, Bool.not_eq_false', decide_eq_true_eq] at e
      obtain ⟨hv0, hal, hpm⟩ := hv e
    · have e' := hl3.2.1.1
      change CmpOp.eq.apply .W64 (BinOp.and.apply .W64 v v) (BitVec.ofNat 64 0) = true at e'
      rw [zero64, decide_eq_true_eq] at e'
      exact absurd e' hv0
    have rg3 := fun {q v} (hx : SState.reg _ q = some v) ↦ tmpl_reg hl3 hx
    have rr := fun {q : Reg64} (hc : calleeSaved q = true) (hx : wRightBack.S2.reg q = some (.reg q)) ↦ (rg3 hx).trans (a2.regs q hc)
    have s23 := s2.trans (s3.sub (bs' := own) ho) fun _ h ↦ h
    have s := s1.trans s23 fun _ h ↦ h
    have z := fun {o v : Nat} (ho : o ∈ [32, 160, 320, 544]) (hw : FW c m o v) ↦ s.word (os := [32, 160, 320, 544]) (by decide) ho hw
    exact .done _ (.inl ⟨hl3.2.2, σ2, v, h.stay he H s (k3.perm hpm) hsub hsub' (gsame s.blocks) ((rr rfl (by decide +kernel)).trans e14) ((rr rfl (by decide +kernel)).trans e12) ((rr rfl (by decide +kernel)).trans e13),
      ⟨hj, z (by decide) hR.limit, ⟨z (by decide) hR.words.1, z (by decide) hR.words.2.1, z (by decide) hR.words.2.2⟩, (rr rfl (by decide +kernel)).trans e15, rg3 (v := .var 23) (by decide +kernel),
        (rg3 (v := .ptr 0 712) (by decide +kernel)).trans (frame_ptr (k := k) (st := st2) H hrs2 704)⟩,
      rg3 (v := .var 21) (by decide +kernel), ⟨rg3 (v := .var 22) (by decide +kernel), rg3 (v := .var 22) (by decide +kernel)⟩, rg3 (v := .var 24) (by decide +kernel), hal⟩)
  refine memalign_step (n := 256 * n) (o := 704) (k := 6) H hpm hSr k1 hl1.2.2.1 ((rg (q := .rdi) (v := .ptr 0 712) (by decide +kernel)).trans f704) (show 704 + 8 ≤ 3840 by decide)
    (by rw [show reg st1.data .rsi = _ from rg (q := .rsi) (v := .lit 64) (by decide +kernel)]; rfl) (by decide) hdx (by omega) r1 (fun st2 σ2 hx hno k2 a2 ↦ ?_) fun st2 σ2 v hx hal hw k2 a2 ↦ ?_
  · have s2 : Stay c [] own st1.data st2.data := .after a2
    exact back st2 σ2 _ _ 0 k2 a2 (.inl rfl) (s2.word (os := [704]) (by decide) (by decide) w704) (fun _ h ↦ h) (fun e ↦ absurd e hx) fun _ ↦ hno
  · refine back st2 σ2 _ _ v k2 a2 (.inr rfl) hw (fun _ h ↦ List.mem_cons_of_mem _ h) (fun _ ↦ ⟨(own_live k2 (.head _)).2.2.1, hal, ?_⟩) fun e ↦ absurd hx e
    rw [show someBlock v (256 * n) = [(v, 256 * n)] from ite_eq_right (by omega), ← List.append_assoc (P.blocks c.a.n), List.append_assoc]
    show (P.blocks c.a.n ++ entBlocks (tab d i).form g q rs ++ (v, 256 * n) :: pv.block 1).Perm ((v, 256 * n) :: (P.blocks c.a.n ++ (entBlocks (tab d i).form g q rs ++ []) ++ pv.block 1))
    rw [List.append_nil]
    exact List.perm_middle

/-- **The right side's terms are copied.** -/
theorem right_fill (he : Entry c) (hp : Placed tableCode k) (hS : 3952 ≤ c.S) : Stretch k 1588 (RightBuf c r i g q rs p σ' lines P d sp bytes pv) (At k 1609 (RightFull c r i g q rs p σ' lines P d sp bytes pv)) := by
  intro m h
  have H : HomeC c := he.home hS
  have h0 := h.grps.act.turn
  have hk := h0.keptC H
  have hi := h0.lt
  have h6 := (he.sizes h0.words.lt.le h0.run).1
  have hT := h0.table.1
  have eT : (tabsAt c.a r i d).getD i default = tab d i := tabsAt_get (h6.symm ▸ hi)
  have hG := (h0.grp_small H)
  rw [eT] at hG hT
  let j := rs.length
  have hj := h.regs.lt
  obtain ⟨-, -, b1, b2, b3⟩ := hG.2 j hj
  let l := rightOf (tab d i).form.groups j
  let n := l.length
  have b1 : n < 2 ^ 51 := b1
  have b2 : n ≤ ((bufOf P i).rights.getD j default).2 := b2
  let own := P.blocks c.a.n ++ (entBlocks (tab d i).form g q rs ++ someBlock p (256 * n)) ++ pv.block 1
  let bs := P.blocks c.a.n ++ entBlocks (tab d i).form g q rs ++ pv.block 1
  have hso : ∀ b ∈ bs, b ∈ own := fun b hb ↦ (List.mem_append.mp hb).elim (fun hb ↦ (List.mem_append.mp hb).elim (fun hb ↦ List.mem_append_left _ (List.mem_append_left _ hb)) fun hb ↦ List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hb)))
    (List.mem_append_right _)
  have hsub : ∀ b ∈ P.blocks c.a.n ++ pv.block 1, b ∈ bs := fun b hb ↦ (List.mem_append.mp hb).elim (fun hb ↦ List.mem_append_left _ (List.mem_append_left _ hb)) (List.mem_append_right _)
  have hent : ∀ b ∈ entBlocks (tab d i).form g q rs, b ∈ bs := fun b hb ↦ List.mem_append_left _ (List.mem_append_right _ hb)
  have hsub' : ∀ b ∈ someBlock q (256 * (tab d i).form.lin.length) ++ rightBlocks (tab d i).form.groups rs, b ∈ bs := fun b hb ↦
    hent b ((List.mem_append.mp hb).elim (fun hb ↦ List.mem_append_left _ (List.mem_append_right _ hb)) (List.mem_append_right _))
  have step : ∀ {m1 m2 : MachineData}, RightBuf c r i g q rs p σ' lines P d sp bytes pv m1 → Stay c [] bs m1 m2 → KeptC c (depth c.m0) σ' lines own m2 →
      (∀ q ∈ [Reg64.rax, .rbx, .rcx, .r8, .r9, .r10, .r12, .r13, .r14, .r15], reg m2 q = reg m1 q) → RightBuf c r i g q rs p σ' lines P d sp bytes pv m2 := fun {m1 m2} h s k1 rr ↦
    have gs : Same m1.dmem m2.dmem g (24 * rs.length) := (some_same (n := 24 * (tab d i).form.groups.length) fun b hx ↦ s.blocks.same (hent b (List.mem_append_left _ (List.mem_append_left _ hx))) le_rfl).head (by omega)
    have z := fun {o v : Nat} (ho : o ∈ [32, 160, 320, 544]) (hw : FW c m1 o v) ↦ s.word (os := [32, 160, 320, 544]) (by decide) ho hw
    have rr := fun q h ↦ rr q h
    ⟨h.grps.stay he H s k1 hsub hsub' gs (rr _ (by simp)) (rr _ (by simp)) (rr _ (by simp)), ⟨h.regs.lt, z (by decide) h.regs.limit, ⟨z (by decide) h.regs.words.1, z (by decide) h.regs.words.2.1, z (by decide) h.regs.words.2.2⟩,
      (rr _ (by simp)).trans h.regs.r15, (rr _ (by simp)).trans h.regs.r8, (rr _ (by simp)).trans h.regs.rbx⟩, (rr _ (by simp)).trans h.rax, ⟨(rr _ (by simp)).trans h.len.1, (rr _ (by simp)).trans h.len.2⟩, (rr _ (by simp)).trans h.r10, h.align⟩
  let vs : List (BitVec 64) := [0, BitVec.ofNat 64 n]
  have hrs : rightBufT.regions (gh c vs) = frameReg c.m0 :: [] := rfl
  refine table_walk (st := ⟨m, _⟩) H hk h0.body.rbp hp wRightBuf hrs trivial trivial rfl rfl ⟨h.len.2, trivial⟩ trivial trivial trivial (fun _ h ↦ by cases h) (bs := []) rfl rfl ⟨trivial, trivial, trivial⟩ (Reaches.refl _)
    ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩, ⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩, trivial⟩
  all_goals
    have rg := fun {q v} (hx : SState.reg _ q = some v) ↦ tmpl_reg hl1 hx
    have ec := hl1.2.1.1
    have h1 : RightBuf c r i g q rs p σ' lines P d sp bytes pv st1.data := step h (s1.sub hso) k1 fun q hq ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact rg (v := .reg .rax) (by decide +kernel)
      · exact rg (v := .reg .rbx) (by decide +kernel)
      · exact rg (v := .reg .rcx) (by decide +kernel)
      · exact rg (v := .reg .r8) (by decide +kernel)
      · exact (rg (v := .var 20) (by decide +kernel)).trans h.len.2.symm
      · exact rg (v := .reg .r10) (by decide +kernel)
      · exact rg (v := .reg .r12) (by decide +kernel)
      · exact rg (v := .reg .r13) (by decide +kernel)
      · exact rg (v := .reg .r14) (by decide +kernel)
      · exact rg (v := .reg .r15) (by decide +kernel)
  · change CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 n)) (BitVec.ofNat 64 0) = true at ec
    rw [zero64, decide_eq_true_eq] at ec
    have hn0 : n = 0 := by
      have := congrArg BitVec.toNat ec
      rwa [ofNat_word (show n < 2 ^ 64 by omega)] at this
    exact .done _ (.inl ⟨hl1.2.2, h1, fun u hu ↦ absurd hu (by show ¬ u < n; omega)⟩)
  change CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 n)) (BitVec.ofNat 64 0) = false at ec
  rw [zero64, decide_eq_false_iff_not] at ec
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun e ↦ ec (by rw [e]; rfl)
  have eb : someBlock p (256 * n) = [(p, 256 * n)] := ite_eq_right (by omega)
  have hpb : (p, 256 * n) ∈ someBlock p (256 * n) := by rw [eb]; exact .head _
  have hq : (p, 256 * n) ∈ own := List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ hpb))
  have hnd := own_nodup hk
  have hdis : ∀ b ∈ bs, b ≠ (p, 256 * n) := fun b hb e ↦ by
    have n1 := (List.nodup_append.mp hnd)
    have n2 := (List.nodup_append.mp n1.1)
    rcases List.mem_append.mp hb with hb | hb
    · rcases List.mem_append.mp hb with hb | hb
      · exact n2.2.2 b hb _ (List.mem_append_right _ hpb) e
      · exact (List.nodup_append.mp n2.2.1).2.2 b hb _ hpb e
    · exact n1.2.2 _ (List.mem_append_right _ (List.mem_append_right _ hpb)) b hb e.symm
  have hbl : (((bufOf P i).rights.getD j default).1, 32 * ((bufOf P i).rights.getD j default).2) ∈ bs := hsub _ (Bind.bufs_mem (h0.table.2.symm ▸ hi) (b3 hn0))
  have hlin : LinAt st1.data.dmem ((bufOf P i).rights.getD j default).1 l := by
    have := (hT.form.rights j hj).2.2
    rw [List.getElem_eq_getD default] at this
    exact lin_keep this ((s1.blocks.same (hso _ hbl) le_rfl).head (by simp only; omega))
  refine splat_loop (own := own) (bs := bs) (l := l) (bl := (((bufOf P i).rights.getD j default).1, 32 * ((bufOf P i).rights.getD j default).2)) (.inr ⟨rfl, rfl, rfl⟩) H hp ⟨hbl, rfl, by simp only; omega⟩ hq
    (by have := h.align; omega) (fun b hb ↦ ⟨hso b hb, hdis b hb⟩) hlin (s1.rbp.trans h0.body.rbp) h1.r10 h1.rax (fun st' h' r' hpc ↦ ?_) n 0 st1 rfl hn0
    ⟨k1, StayW.refl, fun _ _ _ _ ↦ rfl, rg (v := .lit 16) (by decide +kernel), rg (v := .var 20) (by decide +kernel), fun u hu ↦ absurd hu (by simp)⟩ hl1.2.2 r1
  have hd := h'.done
  rw [List.take_length] at hd
  refine .done _ (.inl ⟨hpc, step h1 h'.stay h'.kept fun q hq ↦ ?_, hd⟩)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact h'.regs _ (by decide) (by decide) (by decide)

/-- **The right side's `Vec` is stored.** -/
theorem right_done (he : Entry c) (hp : Placed tableCode k) (hS : 3952 ≤ c.S) : Stretch k 1609 (RightFull c r i g q rs p σ' lines P d sp bytes pv) fun st ↦
    At k 1543 (RightAt c r i g q (rs ++ [p]) σ' lines P d sp bytes pv) st ∨ At k 1625 (GrpsDone c r i g q (rs ++ [p]) σ' lines P d sp bytes pv) st := by
  intro m ⟨h, hterms⟩
  have H : HomeC c := he.home hS
  have h0 := h.grps.act.turn
  have hk := h0.keptC H
  have hi := h0.lt
  have h6 := (he.sizes h0.words.lt.le h0.run).1
  have eT : (tabsAt c.a r i d).getD i default = tab d i := tabsAt_get (h6.symm ▸ hi)
  have hG := (h0.grp_small H)
  rw [eT] at hG
  let j := rs.length
  let u := (tab d i).form.groups.length
  have hj : j < u := h.regs.lt
  have hu : u < 2 ^ 51 := hG.1
  obtain ⟨-, -, b1, -, -⟩ := hG.2 j hj
  let n := (rightOf (tab d i).form.groups j).length
  let xs := someBlock q (256 * (tab d i).form.lin.length) ++ rightBlocks (tab d i).form.groups rs ++ someBlock p (256 * n)
  let own := P.blocks c.a.n ++ (entBlocks (tab d i).form g q rs ++ someBlock p (256 * n)) ++ pv.block 1
  let bs := P.blocks c.a.n ++ xs ++ pv.block 1
  have eb : someBlock g (24 * u) = [(g, 24 * u)] := ite_eq_right (by omega)
  have hpm : own.Perm ((g, 24 * u) :: bs) := by
    show (P.blocks c.a.n ++ (someBlock g (24 * u) ++ _ ++ _ ++ _) ++ pv.block 1).Perm _
    rw [eb]
    simp only [List.append_assoc, List.cons_append, List.nil_append, bs, xs]
    exact List.perm_middle
  have hgo : (g, 24 * u) ∈ own := hpm.mem_iff.mpr (.head _)
  have hnd := List.nodup_cons.mp (hpm.nodup_iff.mp (own_nodup hk))
  have hso : ∀ b ∈ bs, b ∈ own := fun b hb ↦ hpm.mem_iff.mpr (.tail _ hb)
  have hsub : ∀ b ∈ P.blocks c.a.n ++ pv.block 1, b ∈ bs := fun b hb ↦ (List.mem_append.mp hb).elim (fun hb ↦ List.mem_append_left _ (List.mem_append_left _ hb)) (List.mem_append_right _)
  have hxs : ∀ b ∈ xs, b ∈ bs := fun b hb ↦ List.mem_append_left _ (List.mem_append_right _ hb)
  have hw := (own_live hk hgo).2.1
  unfold NoWrap at hw
  simp only at hw
  have eg : ∀ o, o < 24 * u → (off g o).toNat = g.toNat + o := fun o ho ↦ toNat_add_ofNat _ _ (by omega)
  let V := InRange (off g (24 * j)) 24
  have hV : ∀ x, V x ↔ g.toNat + 24 * j ≤ x.toNat ∧ x.toNat < g.toNat + 24 * j + 24 := fun x ↦ by
    show InRange _ _ _ ↔ _
    rw [inRange_iff (by rw [eg _ (by omega)]; omega), eg _ (by omega)]
  have hin : ∀ x, V x → InRange g (24 * u) x := fun x hx ↦ by
    rw [hV] at hx
    exact (inRange_iff (by omega)).mpr (by omega)
  let vs : List (BitVec 64) := [off g (24 * j), BitVec.ofNat 64 j, g, BitVec.ofNat 64 n, p, BitVec.ofNat 64 u]
  have hrs : rightDoneT.regions (gh c vs) = frameReg c.m0 :: [(off g (24 * j), 24)] := rfl
  have hreg : (rightDoneT.regions (gh c vs))[1]? = some (off g (24 * j), 24) := rfl
  have key : ∀ (st1 : MachineState) (S : SState), Match (rightDoneT.envAt k (gh c vs) m) S st1.data → (hasWord rightDoneT S 1 0 (.var 22) && hasWord rightDoneT S 1 8 (.var 23) && hasWord rightDoneT S 1 16 (.var 22)) = true →
      KeptC c (depth c.m0) σ' lines own st1.data → (∀ bs : List (BitVec 64 × Nat), (∀ b ∈ bs, b ∈ own ∧ ∀ q, InRange b.1 b.2 q → ¬ V q) → Stay c [] bs m st1.data) → (∀ q, ¬ scratchRet c.m0 c.S q → ¬ V q → st1.data.dmem.get? q = m.dmem.get? q) →
      reg st1.data .r14 = reg m .r14 → reg st1.data .r12 = reg m .r12 → reg st1.data .r13 = reg m .r13 → Grps c r i g q (rs ++ [p]) [] σ' lines P d sp bytes pv st1.data ∧ Stay c [] bs m st1.data := by
    intro st1 S hM hok k1 hs same e14 e12 e13
    simp only [Bool.and_eq_true] at hok
    obtain ⟨⟨o0, o1⟩, o2⟩ := hok
    have s : Stay c [] bs m st1.data := hs bs fun b hb ↦ ⟨hso b hb, fun x hx hv ↦ hnd.1 (own_eq hk (hso b hb) hgo hx (hin x hv) ▸ hb)⟩
    have e1 : entBlocks (tab d i).form g q (rs ++ [p]) ++ [] = entBlocks (tab d i).form g q rs ++ someBlock p (256 * n) := by
      show _ ++ rightBlocks _ (rs ++ [p]) ++ [] = _
      rw [right_snoc, List.append_nil, ← List.append_assoc]
    have cv : ∀ o, off g (24 * j) + BitVec.ofNat 64 o = off g (24 * j + o) := fun o ↦ off_off _ _ _
    have w0 := leaf_word hM o0 hreg
    have w1 := leaf_word hM o1 hreg
    have w2 := leaf_word hM o2 hreg
    rw [cv] at w0 w1 w2
    have en : (BitVec.ofNat 64 n).toNat = n := ofNat_word (by omega)
    have w0 : WordAt st1.data.dmem (off g (24 * j + 0)) 8 n := en ▸ w0
    have w2 : WordAt st1.data.dmem (off g (24 * j + 16)) 8 n := en ▸ w2
    have sp' := splats_keep hterms (some_same fun b hx ↦ s.blocks.same (hxs b (List.mem_append_right _ hx)) le_rfl)
    refine ⟨⟨h.grps.act.stay he H s (by rw [e1]; exact k1) hsub e14 e12, h.grps.args.stay s, h.grps.lin.stay s fun b hx ↦ hxs b (List.mem_append_left _ (List.mem_append_left _ hx)), fun t ht ↦ ?_, e13.trans h.grps.r13⟩, s⟩
    rw [List.length_append] at ht
    rcases Nat.lt_or_ge t rs.length with hlt | hge
    · have gs : Same m.dmem st1.data.dmem g (24 * j) := Same.of_range fun x hx ↦ by
        rw [inRange_iff (by omega)] at hx
        exact same x (hk.own_stk H hgo (show InRange g (24 * u) x from (inRange_iff (by omega)).mpr (by omega))) fun hv ↦ by rw [hV] at hv; omega
      have := (h.grps.rights.keep gs fun b hx ↦ s.blocks.same (hxs b (List.mem_append_left _ (List.mem_append_right _ hx))) le_rfl) t hlt
      rwa [← List.getD_append _ [p] _ _ hlt] at this
    · obtain rfl : t = j := by simp only [List.length_singleton] at ht; omega
      rw [List.getD_append_right _ _ _ _ (Nat.le_refl _), Nat.sub_self]
      exact ⟨w0, w1, w2, h.align, sp'⟩
  have er : BinOp.add.apply .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (rs ++ [p]).length := by
    rw [add64, ← BitVec.ofNat_add, List.length_append]; rfl
  have test : ∀ b, (!CmpOp.eq.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 u)) = b → decide (j + 1 ≠ u) = b := fun b hb ↦ by
    rw [add64, ← BitVec.ofNat_add, eq64] at hb
    rw [← hb, ← decide_not, decide_eq_decide]
    refine not_congr ⟨fun e ↦ by rw [e], fun e ↦ ?_⟩
    have := congrArg BitVec.toNat e
    rwa [ofNat_word (by omega), ofNat_word (by omega)] at this
  refine held_walk (A := rightDoneT) (vs := vs) (st := ⟨m, _⟩) [(1, 24)] (V := V) (fun x hx ↦ ⟨_, hgo, hin x hx⟩) H hk h0.body.rbp hp wRightDone hrs ⟨(own_seen H hk hgo).part (o := 24 * j) (k := 24) (by simp only; omega) (by decide), trivial⟩ ⟨trivial, trivial⟩
    (fun w hw ↦ by rw [List.mem_singleton.mp hw]; exact ⟨by decide, fun b n hb ↦ by obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hb.symm.trans hreg)); exact ⟨le_rfl, fun _ h ↦ h⟩⟩) rfl rfl
    ⟨h.regs.r15, h.rax, h.len.1, h.len.2, trivial⟩ ⟨frame_in H hrs (.of h.regs.words.1 rfl), frame_in H hrs (.ofNat h.regs.words.2.2), trivial⟩ trivial ⟨?_, trivial⟩ (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) ⟨trivial, trivial, trivial⟩ (Reaches.refl _)
    ⟨⟨8, [], [(1, 0, 24)], depth c.m0, by decide +kernel, by omega, fun st1 hl r1 k1 s' same ↦ ?_⟩, ⟨8, [], [(1, 0, 24)], depth c.m0, by decide +kernel, by omega, fun st1 hl r1 k1 s' same ↦ ?_⟩, trivial⟩
  · show BinOp.add.apply .W64 g (BinOp.mul.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 j) (BinOp.mul.apply .W64 (BitVec.ofNat 64 j) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = off g (24 * j) + BitVec.ofInt 64 0
    rw [add_ofInt_zero, add64, add64, mul64, mul64, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul, show (j + j * 2) * 8 = 24 * j by omega]
  all_goals
    have rg := fun {q v} (hx : SState.reg _ q = some v) ↦ tmpl_reg hl hx
    obtain ⟨hg', s⟩ := key st1 _ hl.1 (by decide +kernel) k1 s' same (rg (v := .reg .r14) (by decide +kernel)) (rg (v := .reg .r12) (by decide +kernel)) (rg (v := .reg .r13) (by decide +kernel))
    have hbx : reg st1.data .rbx = tf c.m0 704 := (rg (v := .reg .rbx) (by decide +kernel)).trans h.regs.rbx
    have z := fun {o v : Nat} (ho : o ∈ [32, 160, 320, 544]) (hw : FW c m o v) ↦ s.word (os := [32, 160, 320, 544]) (by decide) ho hw
  · have ht := of_decide_eq_true (test true hl.2.1.1)
    exact .done _ (.inl (.inl ⟨hl.2.2, hg', ⟨by rw [List.length_append]; show j + 1 < u; omega, z (by decide) h.regs.limit, ⟨z (by decide) h.regs.words.1, z (by decide) h.regs.words.2.1, z (by decide) h.regs.words.2.2⟩,
      (rg (v := .bin .add .W64 (.var 20) (.lit 1)) (by decide +kernel)).trans er, (rg (v := .reg .r8) (by decide +kernel)).trans h.regs.r8, hbx⟩⟩))
  · have ht := of_decide_eq_false (test false hl.2.1.1)
    have el : (rs ++ [p]).length = u := by rw [List.length_append]; show j + 1 = u; omega
    exact .done _ (.inl (.inr ⟨hl.2.2, hg', el, (rg (v := .var 24) (by decide +kernel)).trans (by rw [el]; rfl), rg (v := .var 21) (by decide +kernel), hbx⟩))

/-- **The loop over the groups.** -/
theorem rights (he : Entry c) (hp : Placed tableCode k) (hpm : PosixMemalignSpec c.rt Sr) (hSr : Sr + 3840 + 112 ≤ c.S) : ∀ n rs σ', (tab d i).form.groups.length - rs.length = n →
    Stretch k 1543 (RightAt c r i g q rs σ' lines P d sp bytes pv) (At k 1625 fun m ↦ ∃ σ'' rs, GrpsDone c r i g q rs σ'' lines P d sp bytes pv m) := by
  have hS : 3952 ≤ c.S := by omega
  intro n
  induction n with
  | zero => exact fun rs σ' hn m h ↦ absurd h.2.lt (by omega)
  | succ n ih =>
    intro rs σ' hn
    refine stretch_bind (right_alloc he hp hpm hSr) fun st ⟨hpc, σ2, p, h⟩ ↦ .inr ⟨1588, _, ⟨hpc, h⟩, stretch_bind (right_fill he hp hS) fun st h ↦ .inr ⟨1609, _, h, stretch_bind (right_done he hp hS) fun st h ↦ ?_⟩⟩
    rcases h with h | ⟨hpc, h⟩
    · exact .inr ⟨1543, _, h, ih (rs ++ [p]) σ2 (by rw [List.length_append]; show _ - (_ + 1) = _; omega)⟩
    · exact .inl ⟨hpc, σ2, _, h⟩

/-- **The groups' right sides** (1521 to 1625). -/
theorem grps (he : Entry c) (hp : Placed tableCode k) (hmal : MallocSpec c.rt Sr) (hpm : PosixMemalignSpec c.rt Sr) (hSr : Sr + 3840 + 112 ≤ c.S) :
    Stretch k 1521 (LinDone c r i q σ' lines P d sp bytes pv) (At k 1625 fun m ↦ ∃ σ'' g rs, GrpsDone c r i g q rs σ'' lines P d sp bytes pv m) :=
  stretch_bind (grps_enter he hp hmal hSr) fun _ h ↦ h.elim (fun ⟨hpc, σ2, g, h⟩ ↦ .inr ⟨1543, _, ⟨hpc, h⟩, stretch_bind (rights he hp hpm hSr _ [] σ2 rfl) fun _ ⟨hpc, σ3, rs, h⟩ ↦ .inl ⟨hpc, σ3, g, rs, h⟩⟩) fun ⟨hpc, σ2, g, h⟩ ↦
    .inl ⟨hpc, σ2, g, [], h⟩

/-- **The closure's words** (1625 to 1641 or 1667), and the choice by the number of rows. -/
theorem closure (he : Entry c) (hp : Placed tableCode k) (hS : 3952 ≤ c.S) : Stretch k 1625 (GrpsDone c r i g q rs σ' lines P d sp bytes pv) fun st ↦
    8 ≤ 2 ^ varAt c.a r ∧ At k 1667 (Closed c r i g q rs σ' lines P d sp bytes pv) st ∨ 2 ^ varAt c.a r < 8 ∧ At k 1641 (Closed c r i g q rs σ' lines P d sp bytes pv) st := by
  intro m h
  have H : HomeC c := he.home hS
  have h0 := h.grps.act.turn
  have hk := h0.keptC H
  have hi := h0.lt
  have h6 := (he.sizes h0.words.lt.le h0.run).1
  have eT : (tabsAt c.a r i d).getD i default = tab d i := tabsAt_get (h6.symm ▸ hi)
  have hG := (h0.grp_small H)
  rw [eT] at hG
  have hu := hG.1
  let u := (tab d i).form.groups.length
  have hh := he.half_lt r
  let vs : List (BitVec 64) := [0, BitVec.ofNat 64 u, g, recOf P i, BitVec.ofNat 64 (2 ^ varAt c.a r)]
  have hrs : closureT.regions (gh c vs) = frameReg c.m0 :: [] := rfl
  have fp := frame_ptr (k := k) (st := ⟨m, Host.addrOf (k + 1625)⟩) H hrs
  have ew : BinOp.add.apply .W64 (BinOp.mul.apply .W64 (BitVec.ofNat 64 u) (BitVec.ofNat 64 2)) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (tab d i).form.width := by
    rw [add64, mul64, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
    unfold Summand.width
    congr 1
    omega
  have hwd : (tab d i).form.width < 2 ^ 64 := by unfold Summand.width; omega
  have er : BinOp.add.apply .W64 (BitVec.ofNat 64 56) (recOf P i) = off (recOf P i) 56 := by rw [add64, BitVec.add_comm]
  have test : ∀ b, (!CmpOp.ult.apply .W64 (BitVec.ofNat 64 (2 ^ varAt c.a r)) (BitVec.ofNat 64 8)) = b → decide (8 ≤ 2 ^ varAt c.a r) = b := fun b hb ↦ by
    rw [ult64, ofNat_word (by omega), ofNat_word (by decide)] at hb
    rw [← hb, ← decide_not, decide_eq_decide]
    omega
  refine table_walk (st := ⟨m, _⟩) H hk h0.body.rbp hp wClosure hrs trivial trivial rfl rfl ⟨h.rcx.trans (by rw [h.len]; rfl), h.rax, h.grps.r13, trivial⟩ ⟨frame_in H hrs (.ofNat h.grps.args.half), trivial⟩ trivial trivial (fun _ h ↦ by cases h) (bs := []) rfl rfl
    ⟨trivial, trivial, trivial⟩ (Reaches.refl _) ⟨⟨8, [(448, 472), (1488, 1520), (1304, 1312)], depth c.m0, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩, ⟨8, [(448, 472), (1488, 1520), (1304, 1312)], depth c.m0, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩, trivial⟩
  all_goals
    have tw := fun {o v} (hx : hasWord closureT _ 0 (o + 8) v = true) ↦ tmpl_word H hrs hl1 (o := o) (v := v) hx
    have tn := fun {o a v} (hx : hasWord closureT _ 0 (o + 8) v = true) (hv : v.eval _ = BitVec.ofNat 64 a) (ha : a < 2 ^ 64) ↦ (by have := tw hx; rwa [hv, ofNat_word ha] at this : FW c st1.data o a)
    have ptr := fun {o o' : Nat} (hx : hasWord closureT _ 0 (o + 8) (.ptr 0 ((o' + 8 : Nat) : Int)) = true) ↦ (fp o' ▸ tw hx : WordAt st1.data.dmem (gf c.m0 o) 8 (gf c.m0 o').toNat)
    have rg := fun {q v} (hx : SState.reg _ q = some v) ↦ tmpl_reg hl1 hx
    have hsub : ∀ b ∈ P.blocks c.a.n ++ pv.block 1, b ∈ P.blocks c.a.n ++ (entBlocks (tab d i).form g q rs ++ []) ++ pv.block 1 := fun b hb ↦ (List.mem_append.mp hb).elim (fun hb ↦ List.mem_append_left _ (List.mem_append_left _ hb)) (List.mem_append_right _)
    have hent : ∀ b ∈ entBlocks (tab d i).form g q rs, b ∈ P.blocks c.a.n ++ (entBlocks (tab d i).form g q rs ++ []) ++ pv.block 1 := fun b hb ↦ List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hb))
    have w1504 : FW c st1.data 1504 (off (recOf P i) 56).toNat := by
      have := tw (o := 1504) (v := .bin .add .W64 (.lit 56) (.var 22)) (by decide +kernel)
      exact er ▸ this
    have hC : Closed c r i g q rs σ' lines P d sp bytes pv st1.data := ⟨⟨h.grps.act.stay he H s1 k1 hsub (rg (v := .reg .r14) (by decide +kernel)) (rg (v := .reg .r12) (by decide +kernel)),
        h.grps.lin.stay s1 (fun b hx ↦ hent b (List.mem_append_left _ (List.mem_append_right _ hx))),
        h.grps.rights.keep (by rw [h.len]; exact some_same fun b hx ↦ s1.blocks.same (hent b (List.mem_append_left _ (List.mem_append_left _ hx))) le_rfl) fun b hx ↦ s1.blocks.same (hent b (List.mem_append_right _ hx)) le_rfl, h.len,
        ⟨tn (o := 448) (v := .var 20) (by decide +kernel) rfl (by omega), tw (o := 456) (v := .var 21) (by decide +kernel), tn (o := 464) (v := .var 20) (by decide +kernel) rfl (by omega)⟩,
        ⟨ptr (o := 1488) (o' := 31) (by decide +kernel), ptr (o := 1496) (o' := 952) (by decide +kernel), w1504, ptr (o := 1512) (o' := 448) (by decide +kernel)⟩,
        tn (o := 1304) (v := .bin .add .W64 (.bin .mul .W64 (.var 20) (.lit 2)) (.lit 1)) (by decide +kernel) ew hwd⟩,
      h.grps.args.stay s1, (rg (v := .bin .add .W64 (.lit 56) (.var 22)) (by decide +kernel)).trans er, (rg (v := .reg .rbx) (by decide +kernel)).trans h.rbx, (rg (v := .bin .add .W64 (.bin .mul .W64 (.var 20) (.lit 2)) (.lit 1)) (by decide +kernel)).trans ew,
      rg (v := .var 23) (by decide +kernel)⟩
  · exact .done _ (.inl (.inl ⟨of_decide_eq_true (test true hl1.2.1.1), hl1.2.2, hC⟩))
  · exact .done _ (.inl (.inr ⟨Nat.lt_of_not_le (of_decide_eq_false (test false hl1.2.1.1)), hl1.2.2, hC⟩))

end

end

#guard_axioms grps
#guard_axioms closure

end ProverAsm.Bus.X64.Table.Prove.Msg
