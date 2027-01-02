module

public import ProverAsm.Bus.X64.Table.Prove.Msg.SmallMsgs
import ProverAsm.Bus.X64.Table.Prove.Msg.SmallWalks
import all ProverAsm.Bus.X64.Table.Prove.Msg.SmallWalks
import ProverAsm.Bus.X64.Table.Prove.Msg.Slots
import ProverAsm.Bus.X64.Table.Prove.Msg.ExpandJob
import ProverAsm.Bus.X64.Table.Prove.Msg.Job
import ProverAsm.Bus.X64.Table.Prove.Msg.Facts
import ProverAsm.Bus.X64.Table.Prove.Msg.Join
import ProverAsm.Bus.X64.Table.Prove.Driver
import ProverAsm.Bus.X64.Table.Prove.DropVec
import ProverAsm.Bus.X64.Table.Prove.Send.Proof
import ProverAsm.Bus.X64.Table.Prove.Msg.PushedFrame
import ProverAsm.Bus.X64.BodyKit.Pushed
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Bus.X64.Kit
import ProverAsm.Runtime.X64.ClaimEnds
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# A table's first active round, fewer than eight rows a half: the frees, and the whole path (1984 to 1354)

- `rights_enter`, `right_drop`, `rights_drop`: the right sides' buffers are freed one by one. `vec_drop`: then the buffer of their `Vec`s.
- `highs`: the endpoints' high limbs go to their place, where the path meets that of the larger tables (`Meet`, or `Lined` while there is a linear part).
- `small_path`: from the choice by the number of rows to the message (1641 to 1354), or to a refused allocation.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Msg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Mle (F192.ofE)
open ProverAsm.Bus.X64.Table.Prove.Bind (recOf bufOf SmallMsg)
open ProverAsm.Bus.X64.Table.Prove.Evals (inp ncols sliceOf colP colOf col_at)
open ProverAsm.Bus.X64.Table (WAt SplatsAt)
open ProverAsm.Bus.X64.Table.Exp (ValW)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover


set_option Elab.async false

@[expose] public section

/-- The blocks of the right sides from number `j` on. -/
def rightsFrom (gs : List (Nat × Lin)) (rs : List (BitVec 64)) (j : Nat) : List (BitVec 64 × Nat) := (rs.zipIdx.drop j).flatMap fun x ↦ someBlock x.1 (256 * (rightOf gs x.2).length)

/-- **What is left after both messages**, while the buffers of `entries` are freed; the thread holds `xb` besides the state's buffer `v`. -/
structure Left [Host] (c : TCall) (r i : Nat) (g q v : BitVec 64) (xb : List (BitVec 64 × Nat)) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge)
    (bytes : List UInt8) (pv : VecHdr) (m : MachineData) : Prop where
  act : Act c r i (xb ++ [(v, 192 * widthOf i d)]) σ' lines P d sp bytes pv m
  few : 2 ^ varAt c.a r < 8
  lin : FW c m 952 (tab d i).form.lin.length ∧ FW c m 960 q.toNat ∧ FW c m 1256 (recOf P i).toNat
  rights : FW c m 448 (tab d i).form.groups.length ∧ FW c m 32 g.toNat
  vec : FW c m 432 (widthOf i d) ∧ FW c m 528 v.toNat
  align : v.toNat % 64 = 0
  state : ∀ j < widthOf i d, X8At m.dmem (off v (192 * j)) ((got c r i d).1 j)
  zero : LowAt m.dmem (tf c.m0 352) (got c r i d).2.1 ∧ FW c m 544 (F192.ofE (got c r i d).2.1).c2.toNat
  one : LowAt m.dmem (tf c.m0 320) (got c r i d).2.2.1 ∧ FW c m 896 (F192.ofE (got c r i d).2.2.1).c2.toNat
  quadratic : LowAt m.dmem (tf c.m0 96) (got c r i d).2.2.2 ∧ reg m .r15 = (F192.ofE (got c r i d).2.2.2).c2
  mm13 : Mm m .mm13 (F192.ofE (got c r i d).2.2.2).c0 (F192.ofE (got c r i d).2.2.2).c1

/-- **The head of the loop** (1998), `j` right sides freed: the `Vec`s of the others are there. -/
structure DropAt [Host] (c : TCall) (r i : Nat) (g q : BitVec 64) (rs : List (BitVec 64)) (v : BitVec 64) (j : Nat) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge)
    (bytes : List UInt8) (pv : VecHdr) (m : MachineData) : Prop where
  left : Left c r i g q v (someBlock g (24 * (tab d i).form.groups.length) ++ someBlock q (256 * (tab d i).form.lin.length) ++ rightsFrom (tab d i).form.groups rs j) σ' lines P d sp bytes pv m
  len : rs.length = (tab d i).form.groups.length
  lt : j < rs.length
  vecs : ∀ t, j ≤ t → t < rs.length → WordAt m.dmem (off g (24 * t)) 8 (rightOf (tab d i).form.groups t).length ∧ WordAt m.dmem (off g (24 * t + 8)) 8 (rs.getD t 0).toNat
  r13 : reg m .r13 = off g (24 * j + 8)
  rbx : reg m .rbx = BitVec.ofNat 64 (rs.length - j)

end

public section

section
variable [Host] {c : TCall} {k r i j Sr Sm : Nat} {g q p v : BitVec 64} {rs : List (BitVec 64)} {xb xb' own : List (BitVec 64 × Nat)} {σ' σ'' : RtState} {lines lines' : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {sp : Sponge}
  {bytes : List UInt8} {pv : VecHdr} {m m' : MachineData} {L : List (Nat × Nat)} {bs : List (BitVec 64 × Nat)}

/-- What the thread holds. -/
abbrev ownL (c : TCall) (i : Nat) (v : BitVec 64) (xb : List (BitVec 64 × Nat)) (P : Ptrs) (d : Driver) (pv : VecHdr) : List (BitVec 64 × Nat) := P.blocks c.a.n ++ (xb ++ [(v, 192 * widthOf i d)]) ++ pv.block 1

omit [Host] in
/-- A block among those besides, which is not empty. -/
theorem ownL_mid {x : BitVec 64} {n : Nat} {A B : List (BitVec 64 × Nat)} (h : 0 < n) : (ownL c i v (A ++ someBlock x n ++ B) P d pv).Perm ((x, n) :: ownL c i v (A ++ B) P d pv) := by
  rw [show someBlock x n = [(x, n)] from ite_eq_right (by omega)]
  refine List.perm_iff_count.mpr fun y ↦ ?_
  simp only [ownL, List.count_append, List.count_cons, List.count_nil]
  omega

omit [Host] in
theorem ownL_base {b : BitVec 64 × Nat} (hb : b ∈ ownL c i v [] P d pv) : b ∈ ownL c i v xb P d pv := by
  simp only [ownL, List.mem_append, List.nil_append] at hb ⊢
  tauto

/-- **`Left` across a step.** -/
theorem Left.stay (he : Entry c) (H : HomeC c) (h : Left c r i g q v xb σ' lines P d sp bytes pv m) (s : Stay c L bs m m') (hk : KeptC c (depth c.m0) σ'' lines' (ownL c i v xb' P d pv) m') (hb : ∀ b ∈ ownL c i v [] P d pv, b ∈ bs)
    (h14 : reg m' .r14 = reg m .r14) (h12 : reg m' .r12 = reg m .r12) (h15 : reg m' .r15 = reg m .r15) (h13 : Mm m' .mm13 (F192.ofE (got c r i d).2.2.2).c0 (F192.ofE (got c r i d).2.2.2).c1)
    (hc : ((turnClear L && clearAll L [1664, 1672] && clearAll L [224, 384, 392, 480, 488] && clearAll L [2480, 2488, 1120, 1312]) &&
      (clearAll L [952, 960, 1256, 448, 32, 432, 528, 544, 896] && clearAll L [352, 360] && clearAll L [320, 328] && clearAll L [96, 104])) = true := by decide) : Left c r i g q v xb' σ'' lines' P d sp bytes pv m' := by
  rw [Bool.and_eq_true] at hc
  obtain ⟨c0, hc⟩ := hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
  have w := fun {o v : Nat} (ho : o ∈ [952, 960, 1256, 448, 32, 432, 528, 544, 896]) (hw : FW c m o v) ↦ s.word c1 ho hw
  have hb' : ∀ b ∈ P.blocks c.a.n ++ pv.block 1, b ∈ bs := fun b hx ↦ hb b (by simp only [ownL, List.mem_append, List.nil_append] at hx ⊢; tauto)
  have hvm : (v, 192 * widthOf i d) ∈ bs := hb _ (by simp [ownL])
  exact ⟨h.act.stay he H s hk hb' h14 h12 c0, h.few, ⟨w (by decide) h.lin.1, w (by decide) h.lin.2.1, w (by decide) h.lin.2.2⟩, ⟨w (by decide) h.rights.1, w (by decide) h.rights.2⟩, ⟨w (by decide) h.vec.1, w (by decide) h.vec.2⟩, h.align,
    fun j hj ↦ x8_keep (h.state j hj) ((s.blocks.same hvm le_rfl).part _ _ (by simp only; omega)), ⟨low_stay h.zero.1 s c2, w (by decide) h.zero.2⟩, ⟨low_stay h.one.1 s c3, w (by decide) h.one.2⟩, ⟨low_stay h.quadratic.1 s c4, h15.trans h.quadratic.2⟩, h13⟩

omit [Host] in
theorem rights_all {gs : List (Nat × Lin)} : rightBlocks gs rs = rightsFrom gs rs 0 := rfl

omit [Host] in
theorem rights_next {gs : List (Nat × Lin)} (h : j < rs.length) : rightsFrom gs rs j = someBlock (rs.getD j 0) (256 * (rightOf gs j).length) ++ rightsFrom gs rs (j + 1) := by
  unfold rightsFrom
  rw [List.drop_eq_getElem_cons (by rw [List.length_zipIdx]; exact h), List.flatMap_cons, List.getElem_zipIdx, Nat.zero_add, ← List.getElem_eq_getD (h := h)]

omit [Host] in
theorem rights_end {gs : List (Nat × Lin)} (h : rs.length ≤ j) : rightsFrom gs rs j = [] := by
  unfold rightsFrom
  rw [List.drop_of_length_le (by rw [List.length_zipIdx]; exact h)]
  rfl

/-- The got slot of `free` as a template's word. -/
theorem free_got {f : Nat} (hk : KeptC c f σ' lines own m) : ByteWord m.dmem (gotAddr "free" + BitVec.ofNat 64 0) 8 (Kraken.Labels.label! "free").toBitVec := by
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  exact got_label hk (by decide +kernel)

omit [Host] in
/-- The test of a number against zero. -/
theorem zero_test {n : Nat} (hn : n < 2 ^ 64) {b : Bool} (h : CmpOp.eq.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 0) = b) : decide (n = 0) = b := by
  rw [← h, eq64, decide_eq_decide]
  refine ⟨fun e ↦ by rw [e], fun e ↦ ?_⟩
  have := congrArg BitVec.toNat e
  rwa [ofNat_word hn] at this

/-- **After both messages**, once the buffer of the right sides' `Vec`s is at 32. -/
theorem two_left (he : Entry c) (H : HomeC c) (h : TwoAt c r i g q rs v σ' lines P d sp bytes pv m) (s : Stay c [(32, 40)] bs m m') (hb : ∀ b ∈ ownE c i g q rs ([] ++ [(v, 192 * widthOf i d)]) P d pv, b ∈ bs)
    (hk : KeptC c (depth c.m0) σ'' lines' (ownE c i g q rs ([] ++ [(v, 192 * widthOf i d)]) P d pv) m') (e : ownL c i v xb P d pv = ownE c i g q rs ([] ++ [(v, 192 * widthOf i d)]) P d pv) (h14 : reg m' .r14 = reg m .r14) (h12 : reg m' .r12 = reg m .r12)
    (h15 : reg m' .r15 = reg m .r15) (h13 : Mm m' .mm13 (F192.ofE (got c r i d).2.2.2).c0 (F192.ofE (got c r i d).2.2.2).c1) (hg : FW c m' 32 g.toNat) : Left c r i g q v xb σ'' lines' P d sp bytes pv m' := by
  rw [← e] at hk
  have hE := h.st.ent
  have w := fun {o v : Nat} (ho : o ∈ [952, 960, 1256, 448, 432, 528, 544, 896]) (hw : FW c m o v) ↦ s.word (os := [952, 960, 1256, 448, 432, 528, 544, 896]) (by decide) ho hw
  exact ⟨hE.act.stay he H s hk (fun b hx ↦ hb b (ownE_base hx)) h14 h12, h.st.few, ⟨w (by decide) hE.lin.vec.1, w (by decide) hE.lin.vec.2.1, w (by decide) hE.lin.record⟩, ⟨w (by decide) hE.clo.rights.1, hg⟩, ⟨w (by decide) h.st.vec.1, w (by decide) h.st.vec.2⟩, h.st.align,
    fun j hj ↦ x8_keep (h.st.state j hj) ((s.blocks.same (hb _ (ownE_more (.head _))) le_rfl).part _ _ (by simp only; omega)), ⟨low_stay h.zero.1 s, w (by decide) h.zero.2⟩, ⟨low_stay h.one.1 s, w (by decide) h.one.2⟩, ⟨low_stay h.quadratic.1 s, h15.trans h.quadratic.2⟩, h13⟩

/-- **The loop that frees the right sides begins** (1984). -/
theorem rights_enter (he : Entry c) (hp : Placed tableCode k) (hS : 3952 ≤ c.S) : Stretch k 1984 (TwoAt c r i g q rs v σ' lines P d sp bytes pv) fun st ↦
    At k 1998 (DropAt c r i g q rs v 0 σ' lines P d sp bytes pv) st ∨
      At k 2005 (Left c r i g q v (someBlock g (24 * (tab d i).form.groups.length) ++ someBlock q (256 * (tab d i).form.lin.length)) σ' lines P d sp bytes pv) st := by
  intro m h
  have H : HomeC c := he.home hS
  have hE := h.st.ent
  have h0 := hE.act.turn
  have hk := h0.keptC H
  have hlen := hE.len
  have hG : (tab d i).form.groups.length < 2 ^ 52 := by
    have h1 := (tab_facts he h0.words.lt.le h0.run h0.lt).2.2.1
    have h2 := (cols_few he hE).2.2.1
    omega
  let z := F192.ofE (got c r i d).2.2.2
  have g8 : ∀ o, tf c.m0 o + 8#64 = tf c.m0 (o + 8) := fun o ↦ (gf_add c.m0 o 8).symm
  have w104 : ProverAsm.Runtime.WordAt m.dmem (gf c.m0 104) 8 _ := (g8 96) ▸ h.quadratic.1.2
  let vs : List (BitVec 64) := [0, g, BitVec.ofNat 64 rs.length, 0, 0, 0, 0, 0, 0, z.c0, z.c1]
  have hrs : rightsT.regions (gh c vs) = frameReg c.m0 :: [] := rfl
  refine table_walk (st := ⟨m, _⟩) H hk h0.body.rbp hp wRights hrs trivial trivial rfl rfl trivial ⟨frame_in H hrs (.of hE.clo.rights.2.1 rfl), frame_in H hrs (.ofNat (hlen ▸ hE.clo.rights.2.2)), frame_in H hrs (.of h.quadratic.1.1 rfl), frame_in H hrs (.of w104 rfl), trivial⟩
    trivial trivial (fun _ h ↦ by cases h) (bs := [(96, 16)]) rfl rfl ⟨trivial, trivial, trivial⟩ (Reaches.refl _)
    ⟨⟨8, [(32, 40)], depth c.m0, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩, ⟨8, [(32, 40)], depth c.m0, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩, trivial⟩
  all_goals
    have rg := fun {q v} (hx : SState.reg _ q = some v) ↦ tmpl_reg hl1 hx
    have e1 : ∀ n, CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 n)) (BitVec.ofNat 64 0) = CmpOp.eq.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 0) := fun n ↦ by rw [zero64, eq64]; rfl
    have hL := fun {xb} e ↦ two_left (xb := xb) he H h s1 (fun _ h ↦ h) k1 e (rg (q := .r14) (v := .reg .r14) (by decide +kernel)) (rg (q := .r12) (v := .reg .r12) (by decide +kernel)) (rg (q := .r15) (v := .reg .r15) (by decide +kernel))
      (lanes_at hl1.1 (q := .mm13) (a := .var 28) (b := .var 29) (by decide +kernel)) (tmpl_word H hrs hl1 (o := 32) (v := .var 20) (by decide +kernel))
  · have ec := of_decide_eq_true (zero_test (by omega) ((e1 rs.length).symm.trans hl1.2.1.1))
    refine .done _ (.inl (.inr ⟨hl1.2.2, hL ?_⟩))
    simp only [ownL, ownE, entBlocks, rights_all, rights_end (gs := (tab d i).form.groups) (rs := rs) (j := 0) (by omega), List.append_nil, List.nil_append]
  · have ec := of_decide_eq_false (zero_test (by omega) ((e1 rs.length).symm.trans hl1.2.1.1))
    refine .done _ (.inl (.inl ⟨hl1.2.2, hL ?_, hlen, by omega, fun t _ ht ↦ ?_, (rg (q := .r13) (v := .bin .add .W64 (.var 20) (.lit 8)) (by decide +kernel)).trans (add64 _ _), rg (q := .rbx) (v := .var 21) (by decide +kernel)⟩))
    · simp only [ownL, ownE, entBlocks, rights_all, List.nil_append]
    · obtain ⟨r1, r2, -⟩ := hE.rights t ht
      have sg : Same m.dmem st1.data.dmem g (24 * (tab d i).form.groups.length) := some_same fun b hx ↦ s1.blocks.same (ownE_ent (List.mem_append_left _ (List.mem_append_left _ hx))) le_rfl
      exact ⟨word_same r1 (sg.part _ _ (by omega)), word_same r2 (sg.part _ _ (by omega))⟩

/-- **A right side is freed**, if it has a buffer. -/
theorem right_drop (he : Entry c) (hp : Placed tableCode k) (hfree : FreeSpec c.rt Sr) (hSr : Sr + 3840 + 112 ≤ c.S) : Stretch k 1998 (DropAt c r i g q rs v j σ' lines P d sp bytes pv) fun st ↦
    At k 1998 (fun m ↦ ∃ σ'', DropAt c r i g q rs v (j + 1) σ'' lines P d sp bytes pv m) st ∨
      At k 2005 (fun m ↦ ∃ σ'', Left c r i g q v (someBlock g (24 * (tab d i).form.groups.length) ++ someBlock q (256 * (tab d i).form.lin.length)) σ'' lines P d sp bytes pv m) st := by
  intro m h
  have H : HomeC c := he.home (by omega)
  have h0 := h.left.act.turn
  have hk : KeptC c (depth c.m0) σ' lines (ownL c i v _ P d pv) m := h0.keptC H
  have hlen := h.len
  have hlt := h.lt
  let G := (tab d i).form.groups.length
  let gs := (tab d i).form.groups
  let A := someBlock g (24 * G) ++ someBlock q (256 * (tab d i).form.lin.length)
  let n := (rightOf gs j).length
  let z := F192.ofE (got c r i d).2.2.2
  have hsy : "free" ∈ runtimeSyms := by decide +kernel
  have hgo : ∀ {xb}, (g, 24 * G) ∈ ownL c i v (A ++ xb) P d pv := fun {xb} ↦ by
    have : (g, 24 * G) ∈ A := List.mem_append_left _ (by unfold someBlock; rw [ite_eq_right (by show ¬ 24 * (tab d i).form.groups.length = 0; omega)]; exact .head _)
    simp only [ownL, List.mem_append]
    tauto
  have lg := own_live hk hgo
  have hw := lg.2.1
  have h56 : 24 * G < 2 ^ 56 := lg.2.2.2.1
  unfold NoWrap at hw
  simp only at hw
  have hjG : j < G := by show j < (tab d i).form.groups.length; omega
  obtain ⟨x1, x2⟩ := h.vecs j le_rfl hlt
  have hn64 : n < 2 ^ 64 := Nat.lt_of_lt_of_le (x1.2 ▸ wordOf_lt_pow _ _ 8) (by decide)
  have hn : 0 < n → 256 * n < 2 ^ 56 := fun hn ↦ by
    have hm : (rs.getD j 0, 256 * n) ∈ ownL c i v (A ++ rightsFrom gs rs j) P d pv := by
      rw [rights_next hlt]
      have : (rs.getD j 0, 256 * n) ∈ someBlock (rs.getD j 0) (256 * (rightOf gs j).length) := by unfold someBlock; rw [ite_eq_right (by show ¬ 256 * n = 0; omega)]; exact .head _
      simp only [ownL, List.mem_append]
      tauto
    exact (own_live hk hm).2.2.2.1
  let B := off g (24 * j)
  let vs : List (BitVec 64) := [gotAddr "free", B, BitVec.ofNat 64 (rs.length - j), BitVec.ofNat 64 n, rs.getD j 0, 0, 0, 0, 0, z.c0, z.c1] ++ List.replicate 19 0 ++ uppers m .mm13
  have hrs : dropT.regions (gh c vs) = frameReg c.m0 :: [(gotAddr "free", 8), (B, 24)] := rfl
  have eB : ∀ o, B + BitVec.ofNat 64 o = off g (24 * j + o) := fun o ↦ off_off _ _ _
  have cnt : BinOp.sub.apply .W64 (BitVec.ofNat 64 (rs.length - j)) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (rs.length - (j + 1)) := by
    have h1 : (BitVec.ofNat 64 1).toNat = 1 := by decide
    rw [sub64]
    apply BitVec.eq_of_toNat_eq
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [ofNat_word (show rs.length - j < 2 ^ 64 by omega)]; show 1 ≤ rs.length - j; omega), ofNat_word (show rs.length - j < 2 ^ 64 by omega), ofNat_word (show rs.length - (j + 1) < 2 ^ 64 by omega), h1]
    omega
  have last : ∀ b, CmpOp.eq.apply .W64 (BinOp.sub.apply .W64 (BitVec.ofNat 64 (rs.length - j)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = b → decide (rs.length - (j + 1) = 0) = b := fun b hb ↦ zero_test (by omega) (by rw [← cnt]; exact hb)
  have xm : List.append A [] = A := List.append_nil A
  -- The ends of the turn, from a state with the blocks of the others.
  have fin : ∀ (st1 : MachineState) (σ1 : RtState), Left c r i g q v (A ++ rightsFrom gs rs (j + 1)) σ1 lines P d sp bytes pv st1.data → Same m.dmem st1.data.dmem g (24 * G) → reg st1.data .r13 = off g (24 * (j + 1) + 8) → reg st1.data .rbx = BitVec.ofNat 64 (rs.length - (j + 1)) →
      (rs.length - (j + 1) = 0 ∧ st1.pc = Host.addrOf (k + 2005) ∨ rs.length - (j + 1) ≠ 0 ∧ st1.pc = Host.addrOf (k + 1998)) →
      At k 1998 (fun m ↦ ∃ σ'', DropAt c r i g q rs v (j + 1) σ'' lines P d sp bytes pv m) st1 ∨ At k 2005 (fun m ↦ ∃ σ'', Left c r i g q v (someBlock g (24 * (tab d i).form.groups.length) ++ someBlock q (256 * (tab d i).form.lin.length)) σ'' lines P d sp bytes pv m) st1 := by
    intro st1 σ1 hL sg e13 ebx hpc
    rcases hpc with ⟨e, hpc⟩ | ⟨e, hpc⟩
    · rw [rights_end (by omega), List.append_nil] at hL
      exact .inr ⟨hpc, σ1, hL⟩
    · refine .inl ⟨hpc, σ1, hL, hlen, by omega, fun t h1 h2 ↦ ?_, e13, ebx⟩
      obtain ⟨y1, y2⟩ := h.vecs t (by omega) h2
      have : t < G := by show t < (tab d i).form.groups.length; omega
      exact ⟨word_same y1 (sg.part _ _ (by omega)), word_same y2 (sg.part _ _ (by omega))⟩
  have e32 : B + BitVec.ofInt 64 32 = off g (24 * (j + 1) + 8) := by rw [show BitVec.ofInt 64 32 = BitVec.ofNat 64 32 from rfl, eB]; congr 1
  refine table_walk (st := ⟨m, _⟩) H hk h0.body.rbp hp wDrop hrs ⟨got_seen H hk hsy, (own_seen H hk hgo).part (o := 24 * j) (k := 24) (by simp only; omega) (by decide), trivial⟩ ⟨⟨.inl (by decide), trivial⟩, trivial, trivial⟩ rfl rfl
    ⟨h.r13.trans ((eB 8).symm.trans rfl), h.rbx, trivial⟩ ⟨free_got hk, ?_, ?_, trivial⟩ ⟨rfl, trivial⟩ trivial
    (fun p hp ↦ mem_of_allOf (l := [(RegMm.mm13, eight (.var 28) (.var 29) 49)]) (P := fun p : RegMm × List Sym ↦ VecOk (dropT.envAt k (gh c vs) m) p.2 (m.zmms.get512 p.1)) ⟨vec_two h.left.mm13 rfl, trivial⟩ hp)
    (bs := []) rfl rfl ⟨trivial, trivial, rfl, trivial⟩ (Reaches.refl _)
    ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩, ⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩, ⟨0, [], depth c.m0 + 8, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩, trivial⟩
  · show ByteWord m.dmem (B + BitVec.ofNat 64 0) 8 (BitVec.ofNat 64 n)
    rw [show B + BitVec.ofNat 64 0 = B from BitVec.add_zero _]
    exact .ofNat x1
  · show ByteWord m.dmem (B + BitVec.ofNat 64 8) 8 (rs.getD j 0)
    rw [eB]
    exact .of x2 rfl
  iterate 2
    · have e0 := of_decide_eq_true (zero_test hn64 hl1.2.1.2.1)
      have ec := last _ hl1.2.1.1
      have rg := fun {q v} (hx : SState.reg _ q = some v) ↦ tmpl_reg hl1 hx
      have er : rightsFrom gs rs j = rightsFrom gs rs (j + 1) := by rw [rights_next hlt, show (rightOf gs j).length = 0 from e0]; rfl
      have hL := h.left.stay (xb' := A ++ rightsFrom gs rs (j + 1)) he H s1 (er ▸ k1) (fun b hb ↦ ownL_base hb) (rg (q := .r14) (v := .reg .r14) (by decide +kernel)) (rg (q := .r12) (v := .reg .r12) (by decide +kernel)) (rg (q := .r15) (v := .reg .r15) (by decide +kernel))
        (lanes_at hl1.1 (q := .mm13) (a := .var 28) (b := .var 29) (by decide +kernel))
      refine .done _ (.inl (fin st1 σ' hL (s1.blocks.same hgo le_rfl) ((rg (q := .r13) (v := .ptr 2 32) (by decide +kernel)).trans e32) ((rg (q := .rbx) (v := .bin .sub .W64 (.var 21) (.lit 1)) (by decide +kernel)).trans cnt) ?_))
      first
        | exact .inl ⟨of_decide_eq_true ec, hl1.2.2⟩
        | exact .inr ⟨of_decide_eq_false ec, hl1.2.2⟩
  have hn0 := of_decide_eq_false (zero_test hn64 hl1.2.1.1)
  have rg := fun {q v} (hx : SState.reg _ q = some v) ↦ tmpl_reg hl1 hx
  have hpm : (ownL c i v (A ++ rightsFrom gs rs j) P d pv).Perm ((rs.getD j 0, 256 * n) :: ownL c i v (A ++ rightsFrom gs rs (j + 1)) P d pv) := by
    rw [rights_next hlt, ← List.append_assoc]
    exact ownL_mid (by show 0 < 256 * n; omega)
  refine free_regs H hfree hSr k1 hpm hl1.2.2.1 (rg (q := .rdi) (v := .var 23) (by decide +kernel)) r1 fun st2 σ2 k2 s2 p2 r2 s2r ↦ ?_
  have s12 := s1.trans s2 fun b hb ↦ hpm.mem_iff.mpr (.tail _ hb)
  have g8 : ∀ o, tf c.m0 o + 8#64 = tf c.m0 (o + 8) := fun o ↦ (gf_add c.m0 o 8).symm
  have w96 := h.left.quadratic.1.1
  have w104 : FW c m 104 _ := (g8 96) ▸ h.left.quadratic.1.2
  let vs2 : List (BitVec 64) := [0, off g (24 * j + 8), BitVec.ofNat 64 (rs.length - j), 0, 0, 0, 0, 0, 0, z.c0, z.c1]
  have hrs2 : droppedT.regions (gh c vs2) = frameReg c.m0 :: [] := rfl
  have e24 : BinOp.add.apply .W64 (BitVec.ofNat 64 24) (off g (24 * j + 8)) = off g (24 * (j + 1) + 8) := by rw [add64, BitVec.add_comm, show off g (24 * j + 8) + BitVec.ofNat 64 24 = off g (24 * j + 8 + 24) from off_off _ _ _]; congr 1
  refine table_walk H k2 (s12.rbp.trans h0.body.rbp) hp wDropped hrs2 trivial trivial (p2.trans hl1.2.2.2) rfl
    ⟨((s2r .r13 rfl).trans (rg (v := .ptr 2 8) (by decide +kernel))).trans (eB 8), (s2r .rbx rfl).trans (rg (v := .var 21) (by decide +kernel)), trivial⟩
    ⟨frame_in H hrs2 (.of (s12.word (os := [96]) (by decide) (by decide) w96) rfl), frame_in H hrs2 (.of (s12.word (os := [104]) (by decide) (by decide) w104) rfl), trivial⟩ trivial trivial (fun _ h ↦ by cases h) (bs := [(96, 16)]) rfl rfl
    ⟨trivial, trivial, trivial⟩ r2 ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st3 hl3 r3 k3 s3 ↦ ?_⟩, ⟨8, [], depth c.m0, by decide +kernel, by omega, fun st3 hl3 r3 k3 s3 ↦ ?_⟩, trivial⟩
  all_goals
    have rg3 := fun {q v} (hx : SState.reg _ q = some v) ↦ tmpl_reg hl3 hx
    have ec := last _ hl3.2.1.1
    have s := s12.trans s3 fun _ h ↦ h
    have hL := h.left.stay (xb' := A ++ rightsFrom gs rs (j + 1)) he H s k3 (fun b hb ↦ ownL_base hb) ((rg3 (q := .r14) (v := .reg .r14) (by decide +kernel)).trans ((s2r .r14 rfl).trans (rg (v := .reg .r14) (by decide +kernel))))
      ((rg3 (q := .r12) (v := .reg .r12) (by decide +kernel)).trans ((s2r .r12 rfl).trans (rg (v := .reg .r12) (by decide +kernel)))) ((rg3 (q := .r15) (v := .reg .r15) (by decide +kernel)).trans ((s2r .r15 rfl).trans (rg (v := .reg .r15) (by decide +kernel))))
      (lanes_at hl3.1 (q := .mm13) (a := .var 28) (b := .var 29) (by decide +kernel))
    refine .done _ (.inl (fin st3 σ2 hL (s.blocks.same hgo le_rfl) ((rg3 (q := .r13) (v := .bin .add .W64 (.lit 24) (.var 20)) (by decide +kernel)).trans e24) ((rg3 (q := .rbx) (v := .bin .sub .W64 (.var 21) (.lit 1)) (by decide +kernel)).trans cnt) ?_))
    first
      | exact .inl ⟨of_decide_eq_true ec, hl3.2.2⟩
      | exact .inr ⟨of_decide_eq_false ec, hl3.2.2⟩

/-- **The right sides are freed.** -/
theorem rights_drop (he : Entry c) (hp : Placed tableCode k) (hfree : FreeSpec c.rt Sr) (hSr : Sr + 3840 + 112 ≤ c.S) : ∀ n j σ', rs.length - j = n → Stretch k 1998 (DropAt c r i g q rs v j σ' lines P d sp bytes pv)
    (At k 2005 (fun m ↦ ∃ σ'', Left c r i g q v (someBlock g (24 * (tab d i).form.groups.length) ++ someBlock q (256 * (tab d i).form.lin.length)) σ'' lines P d sp bytes pv m)) := by
  intro n
  induction n with
  | zero => exact fun j σ' hn m h ↦ absurd h.lt (by omega)
  | succ n ih => exact fun j σ' hn ↦ stretch_bind (right_drop he hp hfree hSr) fun st h ↦ h.elim (fun ⟨hpc, σ2, h⟩ ↦ .inr ⟨1998, _, ⟨hpc, h⟩, ih (j + 1) σ2 (by omega)⟩) .inl

/-- **The buffer of the right sides' `Vec`s is freed**, if there is one. -/
theorem vec_drop (he : Entry c) (hp : Placed tableCode k) (hfree : FreeSpec c.rt Sr) (hSr : Sr + 3840 + 112 ≤ c.S) : Stretch k 2005 (Left c r i g q v (someBlock g (24 * (tab d i).form.groups.length) ++ someBlock q (256 * (tab d i).form.lin.length)) σ' lines P d sp bytes pv)
    (At k 2011 (fun m ↦ ∃ σ'', Left c r i g q v (someBlock q (256 * (tab d i).form.lin.length)) σ'' lines P d sp bytes pv m)) := by
  intro m h
  have H : HomeC c := he.home (by omega)
  have h0 := h.act.turn
  have hk : KeptC c (depth c.m0) σ' lines (ownL c i v _ P d pv) m := h0.keptC H
  let n := (tab d i).form.groups.length
  have hn64 : n < 2 ^ 64 := Nat.lt_of_lt_of_le (h.rights.1.2 ▸ wordOf_lt_pow _ _ 8) (by decide)
  let z := F192.ofE (got c r i d).2.2.2
  have hsy : "free" ∈ runtimeSyms := by decide +kernel
  let vs : List (BitVec 64) := [gotAddr "free", 0, BitVec.ofNat 64 n, g, 0, 0, 0, 0, 0, z.c0, z.c1] ++ List.replicate 19 0 ++ uppers m .mm13
  have hrs : vecT.regions (gh c vs) = frameReg c.m0 :: [(gotAddr "free", 8)] := rfl
  refine table_walk (st := ⟨m, _⟩) H hk h0.body.rbp hp wVec hrs ⟨got_seen H hk hsy, trivial⟩ ⟨trivial, trivial⟩ rfl rfl trivial ⟨frame_in H hrs (.ofNat h.rights.1), frame_in H hrs (.of h.rights.2 rfl), free_got hk, trivial⟩ ⟨rfl, trivial⟩ trivial
    (fun p hp ↦ mem_of_allOf (l := [(RegMm.mm13, eight (.var 28) (.var 29) 49)]) (P := fun p : RegMm × List Sym ↦ VecOk (vecT.envAt k (gh c vs) m) p.2 (m.zmms.get512 p.1)) ⟨vec_two h.mm13 rfl, trivial⟩ hp)
    (bs := []) rfl rfl ⟨trivial, rfl, trivial⟩ (Reaches.refl _) ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩, ⟨0, [], depth c.m0 + 8, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩, trivial⟩
  all_goals have rg := fun {q v} (hx : SState.reg _ q = some v) ↦ tmpl_reg hl1 hx
  · have e0 := of_decide_eq_true (zero_test hn64 hl1.2.1.1)
    have er : someBlock g (24 * n) ++ someBlock q (256 * (tab d i).form.lin.length) = someBlock q (256 * (tab d i).form.lin.length) := by rw [e0]; rfl
    exact .done _ (.inl ⟨hl1.2.2, σ', h.stay he H s1 (er ▸ k1) (fun b hb ↦ ownL_base hb) (rg (q := .r14) (v := .reg .r14) (by decide +kernel)) (rg (q := .r12) (v := .reg .r12) (by decide +kernel)) (rg (q := .r15) (v := .reg .r15) (by decide +kernel))
      (lanes_at hl1.1 (q := .mm13) (a := .var 28) (b := .var 29) (by decide +kernel))⟩)
  have hn0 := of_decide_eq_false (zero_test hn64 hl1.2.1.1)
  have hpm : (ownL c i v (someBlock g (24 * n) ++ someBlock q (256 * (tab d i).form.lin.length)) P d pv).Perm ((g, 24 * n) :: ownL c i v (someBlock q (256 * (tab d i).form.lin.length)) P d pv) :=
    ownL_mid (A := []) (B := someBlock q (256 * (tab d i).form.lin.length)) (by omega)
  refine free_regs H hfree hSr k1 hpm hl1.2.2.1 (rg (q := .rdi) (v := .var 22) (by decide +kernel)) r1 fun st2 σ2 k2 s2 p2 r2 s2r ↦ ?_
  have s12 := s1.trans s2 fun b hb ↦ hpm.mem_iff.mpr (.tail _ hb)
  have g8 : ∀ o, tf c.m0 o + 8#64 = tf c.m0 (o + 8) := fun o ↦ (gf_add c.m0 o 8).symm
  have w96 := h.quadratic.1.1
  have w104 : FW c m 104 _ := (g8 96) ▸ h.quadratic.1.2
  let vs2 : List (BitVec 64) := [0, 0, 0, 0, 0, 0, 0, 0, 0, z.c0, z.c1]
  have hrs2 : vecBackT.regions (gh c vs2) = frameReg c.m0 :: [] := rfl
  refine table_walk H k2 (s12.rbp.trans h0.body.rbp) hp wVecBack hrs2 trivial trivial (p2.trans hl1.2.2.2) rfl trivial
    ⟨frame_in H hrs2 (.of (s12.word (os := [96]) (by decide) (by decide) w96) rfl), frame_in H hrs2 (.of (s12.word (os := [104]) (by decide) (by decide) w104) rfl), trivial⟩ trivial trivial (fun _ h ↦ by cases h) (bs := [(96, 16)]) rfl rfl
    ⟨trivial, trivial⟩ r2 ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st3 hl3 r3 k3 s3 ↦ ?_⟩, trivial⟩
  have rg3 := fun {q v} (hx : SState.reg _ q = some v) ↦ tmpl_reg hl3 hx
  have s := s12.trans s3 fun _ h ↦ h
  exact .done _ (.inl ⟨hl3.2.2, σ2, h.stay he H s k3 (fun b hb ↦ ownL_base hb) ((rg3 (q := .r14) (v := .reg .r14) (by decide +kernel)).trans ((s2r .r14 rfl).trans (rg (v := .reg .r14) (by decide +kernel))))
    ((rg3 (q := .r12) (v := .reg .r12) (by decide +kernel)).trans ((s2r .r12 rfl).trans (rg (v := .reg .r12) (by decide +kernel)))) ((rg3 (q := .r15) (v := .reg .r15) (by decide +kernel)).trans ((s2r .r15 rfl).trans (rg (v := .reg .r15) (by decide +kernel))))
    (lanes_at hl3.1 (q := .mm13) (a := .var 28) (b := .var 29) (by decide +kernel))⟩)

/-- **The endpoints' high limbs go to their place**; the paths meet. -/
theorem highs (he : Entry c) (hp : Placed tableCode k) (hS : 3952 ≤ c.S) : Stretch k 2011 (Left c r i g q v (someBlock q (256 * (tab d i).form.lin.length)) σ' lines P d sp bytes pv) fun st ↦
    At k 2024 (Meet c r i v σ' lines P d sp bytes pv) st ∨ At k 2017 (Lined c r i v q σ' lines P d sp bytes pv) st := by
  intro m h
  have H : HomeC c := he.home hS
  have h0 := h.act.turn
  have hk : KeptC c (depth c.m0) σ' lines (ownL c i v _ P d pv) m := h0.keptC H
  let n := (tab d i).form.lin.length
  have hn64 : n < 2 ^ 64 := Nat.lt_of_lt_of_le (h.lin.1.2 ▸ wordOf_lt_pow _ _ 8) (by decide)
  have en : newVecs c r i d = widthOf i d := by
    have h8 := h.few
    unfold newVecs stateVecs rowsAt
    rw [show max 1 (2 ^ (varAt c.a r + 1) / 8) = 1 by rw [Nat.pow_succ]; omega, Nat.one_mul]
  obtain ⟨x, hx⟩ := word_self (d := m.dmem) (a := gf c.m0 552) fun j hj ↦ by rw [← gf_add]; exact hk.stk_map H (H.slot_stk (by show 552 + j < 3840 + 48; omega))
  let z := F192.ofE (got c r i d).2.2.2
  let A := F192.ofE (got c r i d).2.1
  let B := F192.ofE (got c r i d).2.2.1
  let vs : List (BitVec 64) := [0, A.c2, B.c2, x, BitVec.ofNat 64 n, 0, 0, 0, 0, z.c0, z.c1] ++ List.replicate 19 0 ++ uppers m .mm13
  have hrs : highsT.regions (gh c vs) = frameReg c.m0 :: [] := rfl
  refine table_walk (st := ⟨m, _⟩) H hk h0.body.rbp hp wHighs hrs trivial trivial rfl rfl trivial ⟨frame_in H hrs (.ofNat h.lin.1), frame_in H hrs (.of h.zero.2 rfl), frame_in H hrs hx, frame_in H hrs (.of h.one.2 rfl), trivial⟩ trivial trivial
    (fun p hp ↦ mem_of_allOf (l := [(RegMm.mm13, eight (.var 28) (.var 29) 49)]) (P := fun p : RegMm × List Sym ↦ VecOk (highsT.envAt k (gh c vs) m) p.2 (m.zmms.get512 p.1)) ⟨vec_two h.mm13 rfl, trivial⟩ hp)
    (bs := [(544, 16), (32, 16)]) rfl rfl ⟨trivial, trivial, trivial⟩ (Reaches.refl _) ⟨⟨8, [(32, 48)], depth c.m0, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩, ⟨8, [(32, 48)], depth c.m0, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩, trivial⟩
  all_goals
    have rg := fun {q v} (hx : SState.reg _ q = some v) ↦ tmpl_reg hl1 hx
    have w := fun {o v : Nat} (ho : o ∈ [432, 528, 960, 1256]) (hw : FW c m o v) ↦ s1.word (os := [432, 528, 960, 1256]) (by decide) ho hw
    have hM : Made2 c r i v (someBlock q (256 * (tab d i).form.lin.length)) σ' lines P d sp bytes pv st1.data := by
      have ha := h.act.stay he H s1 k1 (fun b hx ↦ by simp only [List.mem_append] at hx ⊢; tauto) (rg (q := .r14) (v := .reg .r14) (by decide +kernel)) (rg (q := .r12) (v := .reg .r12) (by decide +kernel))
      refine ⟨by rw [en]; exact ha, w (by decide) h.lin.2.2, ⟨by rw [en]; exact w (by decide) h.vec.1, w (by decide) h.vec.2⟩, h.align, fun j hj ↦ ?_, ⟨low_stay h.zero.1 s1, tmpl_word H hrs hl1 (o := 32) (v := .var 20) (by decide +kernel)⟩,
        ⟨low_stay h.one.1 s1, tmpl_word H hrs hl1 (o := 40) (v := .var 21) (by decide +kernel)⟩, lanes_at hl1.1 (q := .mm13) (a := .var 28) (b := .var 29) (by decide +kernel), (rg (q := .r15) (v := .reg .r15) (by decide +kernel)).trans h.quadratic.2⟩
      rw [en] at hj
      exact x8_keep (h.state j hj) ((s1.blocks.same (b := (v, 192 * widthOf i d)) (by simp) le_rfl).part _ _ (by simp only; omega))
  · have e0 := of_decide_eq_true (zero_test hn64 hl1.2.1.1)
    have e0 : (tab d i).form.lin.length = 0 := e0
    rw [e0] at hM
    exact .done _ (.inl (.inl ⟨hl1.2.2, hM⟩))
  · have hn0 : (tab d i).form.lin.length ≠ 0 := of_decide_eq_false (zero_test hn64 hl1.2.1.1)
    exact .done _ (.inl (.inr ⟨hl1.2.2, hM, w (by decide) h.lin.2.1, by omega⟩))

/-- **A message is there.** -/
abbrev Sent (c : TCall) (r i : Nat) (lines : Nat → BitVec 64 × Nat) (d : Driver) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr) (m : MachineData) : Prop := ∃ σ'' P', Taken c r i σ'' lines P' d sp bytes pv m

/-- **From the join** to the message. -/
theorem meet_path (he : Entry c) (hp : Placed tableCode k) (hS : 3952 ≤ c.S) : Stretch k 2024 (Meet c r i v σ' lines P d sp bytes pv) (At k 1354 (Sent c r i lines d sp bytes pv)) :=
  stretch_bind (record he hp hS) fun _ h ↦ .inr ⟨2038, _, h, stretch_bind (mix he hp hS) fun _ ⟨hpc, h⟩ ↦ .inl ⟨hpc, _, _, h⟩⟩

/-- **From the join**, while there is a linear part. -/
theorem lined_path (he : Entry c) (hp : Placed tableCode k) (hfree : FreeSpec c.rt Sr) (hSr : Sr + 3840 + 112 ≤ c.S) : Stretch k 2017 (Lined c r i v q σ' lines P d sp bytes pv) (At k 1354 (Sent c r i lines d sp bytes pv)) :=
  stretch_bind (lin_free he hp hfree hSr) fun _ ⟨hpc, _, h⟩ ↦ .inr ⟨2024, _, ⟨hpc, h⟩, meet_path he hp (by omega)⟩

/-- **A table's first active round with fewer than eight rows a half** (1641 to 1354): its state and its message, or a refused allocation. -/
theorem small_path {ke : Nat} (he : Entry c) (hp : Placed tableCode k) (hpe : Placed ProverX64V3Clmul.Bus.ExpandClosure2.code ke) (hms : SmallMsg c.rt Sm) (hpm : PosixMemalignSpec c.rt Sr) (hfree : FreeSpec c.rt Sr) (hSm : Sm + 3840 + 128 ≤ c.S) (hSr : Sr + 3840 + 112 ≤ c.S)
    (hS : 4016 ≤ c.S) : Stretch k 1641 (fun m ↦ Closed c r i g q rs σ' lines P d sp bytes pv m ∧ 2 ^ varAt c.a r < 8) (At k 1354 (Sent c r i lines d sp bytes pv)) := by
  have hS' : 3952 ≤ c.S := by omega
  have rest : ∀ {σ1 v}, Stretch k 2005 (Left c r i g q v (someBlock g (24 * (tab d i).form.groups.length) ++ someBlock q (256 * (tab d i).form.lin.length)) σ1 lines P d sp bytes pv) (At k 1354 (Sent c r i lines d sp bytes pv)) := fun {σ1 v} ↦
    stretch_bind (vec_drop he hp hfree hSr) fun _ ⟨hpc, _, h⟩ ↦ .inr ⟨2011, _, ⟨hpc, h⟩, stretch_bind (highs he hp hS') fun _ h ↦ h.elim (fun h ↦ .inr ⟨2024, _, h, meet_path he hp hS'⟩) fun h ↦ .inr ⟨2017, _, h, lined_path he hp hfree hSr⟩⟩
  refine stretch_bind (vals_alloc he hp hpm hSr) fun _ ⟨hpc, _, _, h⟩ ↦ .inr ⟨1833, _, ⟨hpc, h⟩, stretch_bind (vals_loop he hp hS' _ 0 rfl) fun _ h ↦ .inr ⟨1913, _, h, stretch_bind (small_alloc he hp hpm hSr) fun _ ⟨hpc, _, _, h⟩ ↦ .inr ⟨1940, _, ⟨hpc, h⟩,
    stretch_bind (small_state he hp hpe (by omega)) fun _ h ↦ .inr ⟨1948, _, h, stretch_bind (msg_one he hp hms hSm hS) fun _ ⟨hpc, _, h⟩ ↦ .inr ⟨1972, _, ⟨hpc, h⟩, stretch_bind (msg_two he hp hms hfree hSm hSr hS) fun _ ⟨hpc, _, h⟩ ↦ .inr ⟨1984, _, ⟨hpc, h⟩,
      stretch_bind (rights_enter he hp hS') fun _ h ↦ h.elim (fun h ↦ .inr ⟨1998, _, h, stretch_bind (rights_drop he hp hfree hSr _ 0 _ rfl) fun _ ⟨hpc, _, h⟩ ↦ .inr ⟨2005, _, ⟨hpc, h⟩, rest⟩⟩) fun h ↦ .inr ⟨2005, _, h, rest⟩⟩⟩⟩⟩⟩⟩

end

end

#guard_axioms rights_drop
#guard_axioms vec_drop
#guard_axioms highs
#guard_axioms small_path

end ProverAsm.Bus.X64.Table.Prove.Msg
