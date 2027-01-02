module

public import ProverAsm.Bus.X64.Table.Prove.Msg.SmallVals
public import ProverAsm.Bus.X64.Table.Prove.Msg.Meet
import ProverAsm.Bus.X64.Table.Prove.Msg.SmallWalks
import all ProverAsm.Bus.X64.Table.Prove.Msg.SmallWalks
import ProverAsm.Bus.X64.Table.Prove.Msg.GrpsLoop
import ProverAsm.Bus.X64.Table.Prove.Msg.Slots
import ProverAsm.Bus.X64.Table.Prove.Msg.ExpandJob
import ProverAsm.Bus.X64.Table.Prove.Msg.Job
import ProverAsm.Bus.X64.Table.Prove.Msg.Facts
import ProverAsm.Bus.X64.Table.Prove.Ceil
import ProverAsm.Bus.X64.Table.Jobs.EntFin
import ProverAsm.Bus.X64.Table.Jobs.ExpMem
import ProverAsm.Bus.X64.Table.Jobs.ExpCall
import ProverAsm.Bus.X64.Kit
import ProverAsm.Bus.X64.BodyKit.Arith
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# A table's first active round, fewer than eight rows a half: the state (1913 to 1948)

- `small_alloc`: the buffer `v` of the state, or a refused allocation. The bound of a `Vec`'s capacity holds, and there is a column.
- `ent_spec`: `entries` in the body writes the state's vectors; it reads the two `Vec`s of its closure, the form and the columns' values.
- `small_state`: its call. `Built`: the state after it.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Msg

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Mle (F192.ofE)
open ProverAsm.Bus.X64.Table.Prove.Bind (recOf bufOf)
open ProverAsm.Bus.X64.Table.Prove.Evals (inp ncols sliceOf colP colOf col_at)
open ProverAsm.Bus.X64.Table (WAt SplatsAt)
open ProverAsm.Contract.Bus.Callees (X8At)
open ProverAsm.Bus.X64.Table.Exp (ValW)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover


set_option Elab.async false

@[expose] public section

/-- **The state's buffer `v` is there** (1940), its vectors not yet. -/
structure SBuf [Host] (c : TCall) (r i : Nat) (g q : BitVec 64) (rs : List (BitVec 64)) (p v : BitVec 64) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge)
    (bytes : List UInt8) (pv : VecHdr) (m : MachineData) : Prop where
  sm : Sm c r i g q rs p [(v, 192 * widthOf i d)] σ' lines P d sp bytes pv m
  cap : FW c m 432 (widthOf i d)
  r15 : reg m .r15 = v
  align : v.toNat % 64 = 0

/-- **The state is there** (1948). -/
structure Built [Host] (c : TCall) (r i : Nat) (g q : BitVec 64) (rs : List (BitVec 64)) (p v : BitVec 64) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (sp : Sponge)
    (bytes : List UInt8) (pv : VecHdr) (m : MachineData) : Prop where
  buf : SBuf c r i g q rs p v σ' lines P d sp bytes pv m
  state : ∀ j < widthOf i d, X8At m.dmem (off v (192 * j)) ((got c r i d).1 j)

end

public section

section
variable [Host] {c : TCall} {k r i Sr : Nat} {g q p v : BitVec 64} {rs : List (BitVec 64)} {xb : List (BitVec 64 × Nat)} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {sp : Sponge}
  {bytes : List UInt8} {pv : VecHdr} {m : MachineData}

/-- **The state's buffer.** -/
theorem small_alloc (he : Entry c) (hp : Placed tableCode k) (hpm : PosixMemalignSpec c.rt Sr) (hSr : Sr + 3840 + 112 ≤ c.S) :
    Stretch k 1913 (ValsDone c r i g q rs p σ' lines P d sp bytes pv) (At k 1940 fun m ↦ ∃ σ'' v, SBuf c r i g q rs p v σ'' lines P d sp bytes pv m ∧ ValsTo c i m.dmem p (ncols c i)) := by
  intro m h
  have H : HomeC c := he.home (by omega)
  have h0 := h.sm.ent.act.turn
  have hk := h0.keptC H
  obtain ⟨-, z2, z3, -⟩ := h.sm.ent.sizes he
  have hwl := (state_size he h0.words.lt.le h0.run h0.lt h.sm.ent.act.tau).2.1
  have hsm : "posix_memalign" ∈ runtimeSyms := by decide +kernel
  let n := widthOf i d
  have hn54 : n < 2 ^ 54 := by
    have hT := h0.table
    obtain ⟨hF, hib⟩ := h.sm.ent.form he
    have h1 : n = 1 + 2 * (tab d i).form.groups.length := rfl
    obtain ⟨-, -, f3, -⟩ := tab_facts he h0.words.lt.le h0.run h0.lt
    have := (cols_few he h.sm.ent).2.2.1
    omega
  let own := ownE c i g q rs [(p, 64 * ncols c i)] P d pv
  let vs : List (BitVec 64) := [gotAddr "posix_memalign", BitVec.ofNat 64 n]
  have hrs : smallStateT.regions (gh c vs) = frameReg c.m0 :: [(gotAddr "posix_memalign", 8)] := rfl
  have f704 := frame_ptr (k := k) (st := ⟨m, Host.addrOf (k + 1913)⟩) H hrs 704
  have eby : BinOp.add.apply .W64 (BinOp.shl.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 6)) (BinOp.mul.apply .W64 (BinOp.shl.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 6)) (BitVec.ofNat 64 2)) = BitVec.ofNat 64 (192 * n) := by
    rw [shlE _ (by decide), mul64, (natE _ _).1, add64, (natE _ _).2]
    congr 1
    omega
  refine table_walk (st := ⟨m, _⟩) H hk h0.body.rbp hp wSmallState hrs ⟨got_seen H hk hsm, trivial⟩ ⟨trivial, trivial⟩ rfl rfl ⟨h.sm.rbx.trans f704.symm, trivial⟩ ⟨frame_in H hrs (.ofNat h.sm.ent.clo.width), ?_, trivial⟩ ⟨rfl, trivial⟩ trivial
    (fun _ h ↦ by cases h) (bs := []) rfl rfl ⟨trivial, trivial, rfl, trivial⟩ (Reaches.refl _)
    ⟨⟨8, [], depth c.m0, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩, ⟨8, [(432, 440)], depth c.m0, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩, ⟨0, [(432, 440), (704, 712)], depth c.m0 + 8, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩, trivial⟩
  · show ByteWord m.dmem (gotAddr "posix_memalign" + BitVec.ofNat 64 0) 8 _
    rw [BitVec.add_zero]
    exact got_label hk hsm
  · have ec : (!CmpOp.ult.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 48038396025285290) && !CmpOp.eq.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 48038396025285290)) = true := hl1.2.1.1
    rw [ult64, ofNat_word (by omega), ofNat_word (by decide), decide_eq_true (by omega), Bool.not_true, Bool.false_and] at ec
    cases ec
  · have ec : CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (BitVec.ofNat 64 (192 * n)) (BitVec.ofNat 64 (192 * n))) (BitVec.ofNat 64 0) = true := by
      rw [← eby]
      exact hl1.2.1.1
    rw [zero64, decide_eq_true_eq] at ec
    have := congrArg BitVec.toNat ec
    rw [ofNat_word (by omega)] at this
    exact absurd this (by show ¬ 192 * n = 0; omega)
  have rg := fun {q v} (hx : SState.reg _ q = some v) ↦ tmpl_reg hl1 hx
  have hdx : (reg st1.data .rdx).toNat = 192 * n := by
    rw [show reg st1.data .rdx = _ from rg (q := .rdx) (v := .bin .add .W64 (.bin .shl .W64 (.var 20) (.lit 6)) (.bin .mul .W64 (.bin .shl .W64 (.var 20) (.lit 6)) (.lit 2))) (by decide +kernel)]
    exact (congrArg BitVec.toNat eby).trans (ofNat_word (by omega))
  have h704 : FW c st1.data 704 0 := tmpl_word H hrs hl1 (o := 704) (v := .lit 0) (by decide +kernel)
  have h432 : FW c st1.data 432 n := by
    have := tmpl_word H hrs hl1 (o := 432) (v := .var 20) (by decide +kernel)
    rwa [show (Sym.var 20).eval _ = BitVec.ofNat 64 n from rfl, ofNat_word (by omega)] at this
  have hbp1 : reg st1.data .rbp = rspOf c.m0 - 8#64 := s1.rbp.trans h0.body.rbp
  have hbx1 : reg st1.data .rbx = tf c.m0 704 := (rg (v := .ptr 0 712) (by decide +kernel)).trans f704
  -- Back from the call.
  have back : ∀ (st2 : MachineState) (σ2 : RtState) (own2 : List (BitVec 64 × Nat)) (L : List (Nat × Nat)) (v : BitVec 64), KeptC c (depth c.m0) σ2 lines own2 st2.data → After c.m0 (ownWrites c) ⟨m, Host.addrOf (k + 1913)⟩ st1 "posix_memalign" L own st2 →
      (L = [] ∨ L = [(704, 712)]) → FW c st2.data 704 v.toNat → (∀ b ∈ own, b ∈ own2) → ((reg st2.data .rax).setWidth 32 = 0 → v ≠ 0 ∧ v.toNat % 64 = 0 ∧ (ownE c i g q rs [(p, 64 * ncols c i), (v, 192 * n)] P d pv).Perm own2) →
      ((reg st2.data .rax).setWidth 32 ≠ 0 → Host.refuses) →
      Eventually (step1 Host.exe) (fun st ↦ At k 1940 (fun m ↦ ∃ σ'' v, SBuf c r i g q rs p v σ'' lines P d sp bytes pv m ∧ ValsTo c i m.dmem p (ncols c i)) st ∨ TableRefused k ⟨m, Host.addrOf (k + 1913)⟩ st) st2 := by
    intro st2 σ2 own2 L v k2 a2 hL x1 ho hv hn2
    have s2 : Stay c [(704, 712)] own st1.data st2.data := (Stay.after a2).more fun r hr ↦ by rcases hL with rfl | rfl <;> [cases hr; exact hr]
    let vs2 : List (BitVec 64) := [0, reg st2.data .rax, v]
    have hrs2 : smallBufT.regions (gh c vs2) = frameReg c.m0 :: [] := rfl
    have f2 := frame_ptr (k := k) (st := st2) H hrs2 704
    have s12 := s1.trans s2 fun _ h ↦ h
    refine table_walk H k2 (s2.rbp.trans hbp1) hp wSmallBuf hrs2 trivial trivial (a2.pc.trans hl1.2.2.2) rfl ⟨rfl, ((a2.regs .rbx rfl).trans hbx1).trans f2.symm, trivial⟩
      ⟨frame_in H hrs2 (.of x1 rfl), trivial⟩ trivial trivial (fun _ h ↦ by cases h) (bs := []) rfl rfl
      ⟨rfl, rfl, trivial, trivial⟩ (Reaches.refl _) ⟨⟨0, [], depth c.m0 + 8, by decide +kernel, by omega, fun st3 hl3 r3 k3 s3 ↦ ?_⟩, ⟨0, [], depth c.m0 + 8, by decide +kernel, by omega, fun st3 hl3 r3 k3 s3 ↦ ?_⟩,
        ⟨8, [], depth c.m0, by decide +kernel, by omega, fun st3 hl3 r3 k3 s3 ↦ ?_⟩, trivial⟩
    · have e := hl3.2.1.1
      change (!CmpOp.eq.apply .W32 (BinOp.and.apply .W32 (reg st2.data .rax) (reg st2.data .rax)) (BitVec.ofNat 64 0)) = true at e
      rw [zero32, Bool.not_eq_true', decide_eq_false_iff_not] at e
      refine .done _ (.inr (refused_of (memalign_sites 1929 (by decide)) rfl (refused_raw hl3.2.2.1 ?_ (hn2 e)) (hl1.2.2.2 ▸ a2.answered (fun v ↦ v.setWidth 32 ≠ 0) e st3 r3)))
      rw [show reg st3.data .rdi = BitVec.ofNat 64 64 from tmpl_reg hl3 (show wSmallBuf.S0.reg .rdi = some (.lit 64) by decide +kernel)]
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
    have rr := fun {q : Reg64} (hc : calleeSaved q = true) (hx : wSmallBuf.S2.reg q = some (.reg q)) (hx1 : wSmallState.S2.reg q = some (.reg q)) ↦ ((rg3 hx).trans (a2.regs q hc)).trans (rg hx1)
    have s3' := s3.sub (bs' := own) ho
    have s := s12.trans s3' fun _ h ↦ h
    have hS := h.sm.stay (xb' := [(v, 192 * n)]) he H s (k3.perm hpm) (fun _ hb ↦ ownE_cons.mem_iff.mpr (.tail _ hb)) (rr (q := .r14) rfl (by decide +kernel) (by decide +kernel)) (rr (q := .r12) rfl (by decide +kernel) (by decide +kernel))
      (rr (q := .r13) rfl (by decide +kernel) (by decide +kernel)) (((rg3 (v := .ptr 0 712) (by decide +kernel)).trans f2).trans h.sm.rbx.symm)
    exact .done _ (.inl ⟨hl3.2.2, σ2, v, ⟨hS, (s2.trans s3' fun _ h ↦ h).word (os := [432]) (by decide) (by decide) h432, rg3 (v := .var 21) (by decide +kernel), hal⟩, h.vals.keep (s.blocks.same (ownE_more (.head _)) le_rfl) (by simp only; omega)⟩)
  refine memalign_step (n := 192 * n) (o := 704) (k := 6) H hpm hSr k1 hl1.2.2.1 ((rg (q := .rdi) (v := .ptr 0 712) (by decide +kernel)).trans f704) (show 704 + 8 ≤ 3840 by decide)
    (by rw [show reg st1.data .rsi = _ from rg (q := .rsi) (v := .lit 64) (by decide +kernel)]; rfl) (by decide) hdx (by omega) r1 (fun st2 σ2 hx hno k2 a2 ↦ ?_) fun st2 σ2 v hx hal hw k2 a2 ↦ ?_
  · have s2 : Stay c [] own st1.data st2.data := .after a2
    exact back st2 σ2 _ _ 0 k2 a2 (.inl rfl) (s2.word (os := [704]) (by decide) (by decide) h704) (fun _ h ↦ h) (fun e ↦ absurd e hx) fun _ ↦ hno
  · exact back st2 σ2 _ _ v k2 a2 (.inr rfl) hw (fun _ h ↦ List.mem_cons_of_mem _ h) (fun _ ↦ ⟨(own_live k2 (.head _)).2.2.1, hal, ownE_two⟩) fun e ↦ absurd hx e

/-! ## `entries` -/

section
open ProverX64V3Clmul.Whir.Slots (Cx Good Obj WObj)
open ProverAsm.FieldE (F192)
open ProverAsm.Bus.X64.Table (VecW VecW.of_agree x8At_iff getD_get TblAt)
open ProverAsm.Bus.X64.Table.Ent (EntG EntMem Coefs TermAt ValAt entries_run entF_value tblE)

/-- What `entries` may read: the blocks that the thread holds besides the state's buffer, the frame, the call's read-only data. -/
def EntR (c : TCall) (own : List (BitVec 64 × Nat)) (x : BitVec 64) : Prop := InRegions own x ∨ (∃ o < 3840, x = gf c.m0 o) ∨ InRegions (inputs c ++ consts) x

/-- A call of `entries` in the body. -/
def entCx (c : TCall) (own : List (BitVec 64 × Nat)) (v : BitVec 64) (w : Nat) (m : MachineData) : Cx := { m0 := m, S := 40, fsz := 40, R := EntR c own, O := InRange v (192 * w) }

omit [Host] in
theorem form_words {dm : DataMem} {p : BitVec 64} {l : Lin} (h : SplatsAt dm p l) : ∃ f : Nat → Nat → F192, ∀ i < l.length, VecW dm (off p (256 * i + 64)) (f i) ∧ ∀ j < 8, (f i j).toE = (l.getD i default).2 := by
  have h1 : ∀ i, ∃ f, i < l.length → VecW dm (off p (256 * i + 64)) f ∧ ∀ j < 8, (f j).toE = (l.getD i default).2 := fun i ↦ by
    by_cases hi : i < l.length
    · obtain ⟨f, hf⟩ := x8At_iff.1 (h i hi).2
      exact ⟨f, fun _ ↦ by rw [getD_get _ hi]; exact hf⟩
    · exact ⟨fun _ ↦ ⟨0, 0, 0⟩, fun h ↦ absurd h hi⟩
  choose f hf using h1
  exact ⟨f, hf⟩

/-- **`entries` in the body**: it writes the state's vectors, and the forty bytes of its stack. -/
theorem ent_run {ke : Nat} (he : Entry c) (H : HomeC c) (hpe : Placed ProverX64V3Clmul.Bus.ExpandClosure2.code ke) (hS : 4000 ≤ c.S) (h : SBuf c r i g q rs p v σ' lines P d sp bytes pv m) (hv : ValsTo c i m.dmem p (ncols c i)) {m1 : MachineData}
    (k1 : KeptC c (depth c.m0 + 8) σ' lines (ownE c i g q rs [(p, 64 * ncols c i), (v, 192 * widthOf i d)] P d pv) m1) (s1 : Stay c [] (ownE c i g q rs [(p, 64 * ncols c i), (v, 192 * widthOf i d)] P d pv) m m1)
    (hdi : reg m1 .rdi = gf c.m0 1488) (hsi : reg m1 .rsi = p) (hdx : reg m1 .rdx = BitVec.ofNat 64 (ncols c i)) (hcx : reg m1 .rcx = v) (h8 : reg m1 .r8 = BitVec.ofNat 64 (widthOf i d)) (hrule : CallRule m1) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m1 ∧ rspOf st.data = rspOf m1 + 8#64 ∧ NativeRustcX64.Saved m1 st.data ∧ SameOutside m1.dmem st.data.dmem (fun q ↦ scratch m1 40 q ∨ InRange v (192 * widthOf i d) q) ∧ st.data.df = false ∧
      ∀ j < widthOf i d, X8At st.data.dmem (off v (192 * j)) ((got c r i d).1 j)) ⟨m1, Host.addrOf (ke + 0)⟩ := by
  have h0 := h.sm.ent.act.turn
  have hE := h.sm.ent
  have hi := h0.lt
  let n := ncols c i
  let w := widthOf i d
  let own := ownE c i g q rs [(p, 64 * n)] P d pv
  have hpm : (ownE c i g q rs [(p, 64 * n), (v, 192 * w)] P d pv).Perm ((v, 192 * w) :: own) := ownE_two
  have hsub : ∀ b ∈ own, b ∈ ownE c i g q rs [(p, 64 * n), (v, 192 * w)] P d pv := fun b hb ↦ hpm.mem_iff.mpr (.tail _ hb)
  have hvo : (v, 192 * w) ∈ ownE c i g q rs [(p, 64 * n), (v, 192 * w)] P d pv := hpm.mem_iff.mpr (.head _)
  have hne : ∀ b ∈ own, b ≠ (v, 192 * w) := fun b hb e ↦ (List.nodup_cons.mp (hpm.nodup_iff.mp (own_nodup k1))).1 (e ▸ hb)
  have hpo : (p, 64 * n) ∈ own := ownE_more (.head _)
  have hbase : ∀ b ∈ ownE c i g q rs [] P d pv, b ∈ own := fun b hb ↦ ownE_cons.mem_iff.mpr (.tail _ hb)
  have lv := own_live k1 hvo
  have lp := own_live k1 (hsub _ hpo)
  have hr0 := H.rsp
  have hd := H.depth
  have eB : LocalArea.bytes = 3840 := rfl
  have e1 : (rspOf m1).toNat = (rspOf c.m0).toNat - (depth c.m0 + 8) := (congrArg BitVec.toNat k1.rsp).trans (H.sub (by omega))
  have sc1 : ∀ x, scratchRet m1 40 x ↔ (rspOf m1).toNat - 40 ≤ x.toNat ∧ x.toNat < (rspOf m1).toNat + 8 := fun x ↦ ProverX64V3Clmul.KeccakGkr.scratchRet_iff (by omega) (by omega)
  have low : ∀ x, scratchRet m1 40 x → scratchRet c.m0 c.S x := fun x hx ↦ H.stkR.mpr (by have := (sc1 x).1 hx; omega)
  have hn2 := (cols_few he hE).2.2.1
  obtain ⟨hF, hib⟩ := hE.form he
  obtain ⟨-, -, -, f4, f5⟩ := tab_facts he h0.words.lt.le h0.run hi
  have hnw : ∀ b ∈ own, NoWrap b.1 b.2 := fun b hb ↦ (own_live k1 (hsub b hb)).2.1
  -- The facts in the callee's memory.
  have clo := hE.clo.stay s1
  have lin := hE.lin.stay s1 fun b hb ↦ hsub b (hbase b (ownE_ent (List.mem_append_left _ (List.mem_append_right _ hb))))
  have rig := hE.rights.keep (d' := m1.dmem) (by rw [hE.len]; exact some_same fun b hx ↦ s1.blocks.same (hsub b (hbase b (ownE_ent (List.mem_append_left _ (List.mem_append_left _ hx))))) le_rfl) fun b hx ↦
    s1.blocks.same (hsub b (hbase b (ownE_ent (List.mem_append_right _ hx)))) le_rfl
  have htb : (P.tables, 6 * tableBytes) ∈ ownE c i g q rs [] P d pv := ownE_base (List.mem_append_left _ (List.mem_append_left _ (.head _)))
  have form : FormAt m1.dmem (off (recOf P i) 56) (bufOf P i) (tab d i).form := hF.keep (by
      have := (s1.blocks.same (hsub _ (hbase _ htb)) (n := 6 * tableBytes) le_rfl).part (tableBytes * i + 56) 96 (by simp only [tableBytes]; omega)
      rwa [← off_off] at this) fun b hb ↦ s1.blocks.same (hsub b (hbase b (ownE_base (Bind.bufs_mem (pv := pv) hib hb)))) le_rfl
  have vals : ValsTo c i m1.dmem p n := hv.keep (s1.blocks.same (hsub _ hpo) le_rfl) (by simp only; omega)
  -- The call's bytes.
  let x : Cx := entCx c own v w m1
  have hgood : Good x := by
    refine ⟨⟨by show 40 ≤ (rspOf m1).toNat; omega, by show (rspOf m1).toNat + 8 ≤ _; omega, fun t ht ↦ ?_⟩, hrule.1, Nat.le_refl _, hrule.2, fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · have e2 : (rspOf m1 - 40#64).toNat = (rspOf m1).toNat - 40 := ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (by show 40 ≤ _; omega)
      have ht : t < 48 := ht
      have e3 : (rspOf m1 - 40#64 + BitVec.ofNat 64 t).toNat = (rspOf m1).toNat - 40 + t := by rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by omega), e2]
      have e4 : 40 ≤ (rspOf m1).toNat := by omega
      exact k1.stk_map H (low _ ((sc1 _).2 ⟨by show _ ≤ (rspOf m1 - 40#64 + BitVec.ofNat 64 t).toNat; rw [e3]; omega, by show (rspOf m1 - 40#64 + BitVec.ofNat 64 t).toNat < _; rw [e3]; omega⟩))
    · rcases ha with ⟨b, hb, ha⟩ | ⟨o, ho, rfl⟩ | ha
      · have hm := (own_live k1 (hsub b hb)).1 (a - b.1).toNat ha
        rw [eq_add_off] at hm
        exact ⟨hm, fun hx ↦ k1.own_stk H (hsub b hb) ha (low _ hx), fun hx ↦ hne b hb (own_eq k1 (hsub b hb) hvo ha hx)⟩
      · have hst : scratchRet c.m0 c.S (gf c.m0 o) := H.slot_stk (by omega)
        have hg := H.gf_nat (o := o) (by omega)
        exact ⟨k1.stk_map H hst, fun hx ↦ by have := (sc1 _).1 hx; omega, fun hx ↦ k1.own_stk H hvo hx hst⟩
      · obtain ⟨-, a2, -, -, -, a6⟩ := he.ro.now H k1 ha
        obtain ⟨b, hb, hx⟩ := ha
        exact ⟨a2, fun hx ↦ a6 (low _ hx), fun hx' ↦ not_both_of_apart (he.ro_own H k1 hb (Nat.pos_of_ne_zero fun e ↦ by unfold InRange at hx; omega) hvo) (he.ro.off b hb).1 lv.2.1 hx hx'⟩
    · have hm := lv.1 (a - v).toNat ha
      rw [show v + BitVec.ofNat 64 (a - v).toNat = a from eq_add_off] at hm
      exact ⟨hm, fun hx ↦ k1.own_stk H hvo ha (low _ hx)⟩
  have fr : ∀ o l, 0 < l → o + l ≤ 3840 → Obj x (gf c.m0 o) l := fun o l h1 h2 ↦ by
    have hg := H.gf_nat (o := o) (by omega)
    exact ⟨by unfold NoWrap; omega, h1, fun t ht ↦ .inr (.inl ⟨o + t, by omega, (gf_add _ _ _).symm⟩)⟩
  have fo : ∀ o j l, 0 < l → o + j + l ≤ 3840 → Obj x (off (gf c.m0 o) j) l := fun o j l h1 h2 ↦ by rw [show off (gf c.m0 o) j = gf c.m0 (o + j) from (gf_add _ _ _).symm]; exact fr _ _ h1 h2
  have bk : ∀ {a : BitVec 64} {l : Nat}, Hld own (a, l) → 0 < l → Obj x a l := fun {a l} h1 h2 ↦ ⟨h1.1, h2, fun t ht ↦ .inl (h1.2 _ (inRange_lt' ht))⟩
  have wn : ∀ {a : BitVec 64} {o l : Nat}, WordAt m1.dmem (off a o) 8 l → WAt m1.dmem a o (BitVec.ofNat 64 l) := fun h ↦ ProverAsm.Bus.X64.Table.wAt_of_wordAt h
  have ww : ∀ {a : BitVec 64} {o : Nat} {y : BitVec 64}, WordAt m1.dmem (off a o) 8 y.toNat → WAt m1.dmem a o y := fun h ↦ by
    have := wn h
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  have fw : ∀ {o j j' l : Nat}, FW c m1 (o + j + j') l → WordAt m1.dmem (off (off (gf c.m0 o) j) j') 8 l := fun {o j j' l} h ↦ by
    rw [off_off, show off (gf c.m0 o) (j + j') = gf c.m0 (o + (j + j')) from (gf_add _ _ _).symm, ← Nat.add_assoc]
    exact h
  have uw : ∀ {a : BitVec 64} {o o' l : Nat}, UsizeAt m1.dmem (off a (o + o')) l → WordAt m1.dmem (off (off a o) o') 8 l := fun h ↦ by rw [off_off]; exact wordAt_of_usizeAt h
  obtain ⟨lw, hlw⟩ := form_words lin.terms
  have hrw : ∀ j, ∃ f : Nat → Nat → F192, j < (tab d i).form.groups.length → ∀ t < (rightOf (tab d i).form.groups j).length, VecW m1.dmem (off (rs.getD j 0) (256 * t + 64)) (f t) ∧ ∀ l < 8, (f t l).toE = ((rightOf (tab d i).form.groups j).getD t default).2 := fun j ↦ by
    by_cases hj : j < (tab d i).form.groups.length
    · obtain ⟨f, hf⟩ := form_words (rig j (hE.len.symm ▸ hj)).2.2.2.2
      exact ⟨f, fun _ ↦ hf⟩
    · exact ⟨fun _ _ ↦ ⟨0, 0, 0⟩, fun h ↦ absurd h hj⟩
  choose rw' hrw using hrw
  let y : EntG := { ent := gf c.m0 1488, form := off (recOf P i) 56, linV := gf c.m0 952, rightsV := gf c.m0 448, linP := q, groupsP := (bufOf P i).groups.1, rightsP := g, rightP := fun j ↦ rs.getD j 0, vals := p, out := v, n := n,
                    s := (tab d i).form, kw := valW c i, lw := lw, rw := rw' }
  have val : ∀ t < n, ValAt x (off p (64 * t)) (valW c i t) := fun t ht ↦ by
    have hpw := lp.2.1
    unfold NoWrap at hpw
    simp only at hpw
    refine ⟨bk (hld_of (n := 64 * n) hnw (fun b hb ↦ ?_) (by omega)) (by decide), ?_, vals t ht⟩
    · unfold someBlock at hb
      split at hb
      · cases hb
      · exact List.mem_singleton.mp hb ▸ hpo
    · have e : (off p (64 * t)).toNat = p.toNat + 64 * t := toNat_add_ofNat _ _ (by omega)
      have := h.sm.align
      omega
  have term : ∀ {a : BitVec 64} {l : Lin} {f : Nat → Nat → F192}, (∀ b ∈ someBlock a (256 * l.length), b ∈ own) → a.toNat % 64 = 0 → SplatsAt m1.dmem a l → (∀ t < l.length, VecW m1.dmem (off a (256 * t + 64)) (f t) ∧ ∀ j < 8, (f t j).toE = (l.getD t default).2) →
      (∀ z ∈ l, z.1 ∈ (tab d i).form.used) → ∀ t < l.length, TermAt x (off a (256 * t)) (l.getD t default).1 (f t) ∧ (l.getD t default).1 < n ∧ ValAt x (off p (64 * (l.getD t default).1)) (valW c i (l.getD t default).1) := by
    intro a l f hb ha hs hf hu t ht
    have hc : (l.getD t default).1 < n := f4 _ (hu _ (by rw [getD_get _ ht]; exact List.getElem_mem ht))
    have hm := hb (a, 256 * l.length) (by unfold someBlock; rw [ite_eq_right (by omega)]; exact .head _)
    have hw := hnw _ hm
    unfold NoWrap at hw
    simp only at hw
    have e : (off a (256 * t)).toNat = a.toNat + 256 * t := toNat_add_ofNat _ _ (by omega)
    refine ⟨⟨bk (hld_of hnw hb (by omega)) (by decide), by omega, ?_, by rw [off_off]; exact (hf t ht).1⟩, hc, val _ hc⟩
    have := wordAt_of_usizeAt (hs t ht).1
    rw [getD_get _ ht]
    exact wn (by rw [show off (off a (256 * t)) 0 = off a (256 * t) from BitVec.add_zero _]; exact this)
  have hent : ∀ b ∈ entBlocks (tab d i).form g q rs, b ∈ own := fun b hb ↦ hbase b (ownE_ent hb)
  have hbuf : ∀ {b : BitVec 64 × Nat}, b ∈ ((bufOf P i).lin.1, 32 * (bufOf P i).lin.2) :: ((bufOf P i).rights.map fun r : BitVec 64 × Nat ↦ (r.1, 32 * r.2)) ++ [((bufOf P i).groups.1, 32 * (bufOf P i).groups.2), ((bufOf P i).used.1, 8 * (bufOf P i).used.2)] →
      ∀ z ∈ someBlock b.1 b.2, z ∈ own := fun hb z hz ↦ hbase z (ent_buf hib hb z hz)
  have hgl := form.groups.1.le
  have hGs : Hld own (off (off (recOf P i) 56) 32, 16) := by
    rw [off_off, off_off]
    refine hld_of (n := 6 * tableBytes) hnw (fun b hb ↦ ?_) (by simp only [tableBytes]; omega)
    unfold someBlock at hb
    rw [ite_eq_right (by decide)] at hb
    exact List.mem_singleton.mp hb ▸ hbase _ htb
  have hlt : ∀ {a : BitVec 64} {l : Lin}, (∀ b ∈ someBlock a (256 * l.length), b ∈ own) → l.length < 2 ^ 64 := fun {a l} hb ↦ by
    by_cases h0 : l.length = 0
    · omega
    · have hm := hb (a, 256 * l.length) (by unfold someBlock; rw [ite_eq_right (by omega)]; exact .head _)
      have := (own_live k1 (hsub _ hm)).2.2.2.1
      simp only at this
      omega
  have hbl : ∀ b ∈ someBlock q (256 * (tab d i).form.lin.length), b ∈ own := fun b hb ↦ hent b (List.mem_append_left _ (List.mem_append_right _ hb))
  obtain ⟨⟨_, -, v2, v3, -⟩, -⟩ := form.groups.1
  rw [off_off] at v2 v3
  have M : EntMem x y := by
    refine ⟨fo 1488 8 24 (by decide) (by decide), fo 952 8 16 (by decide) (by decide), bk hGs (by decide), fo 448 8 16 (by decide) (by decide), ww (fw (o := 1488) (j := 8) (j' := 0) clo.ent.2.1), ww (fw (o := 1488) (j := 8) (j' := 8) clo.ent.2.2.1),
      ww (fw (o := 1488) (j := 8) (j' := 16) clo.ent.2.2.2), ww (fw (o := 952) (j := 8) (j' := 0) lin.vec.2.1), wn (fw (o := 952) (j := 8) (j' := 8) lin.vec.2.2), ww (uw (o := 32) (o' := 0) v2), wn (uw (o := 32) (o' := 8) v3),
      ww (fw (o := 448) (j := 8) (j' := 0) clo.rights.2.1), wn (fw (o := 448) (j := 8) (j' := 8) clo.rights.2.2), hlt hbl, term hbl lin.align lin.terms hlw fun z hz ↦ f5.1 z hz, fun j hj ↦ ?_, ?_, by show n < _; omega, ?_, ?_⟩
    · have hj : j < (tab d i).form.groups.length := hj
      have hjr : j < rs.length := hE.len.symm ▸ hj
      obtain ⟨g1, g2, -⟩ := form.rights j hj
      have hg := f5.2 _ (List.getElem_mem hj)
      have eg : y.group j = (tab d i).form.groups[j] := getD_get _ hj
      obtain ⟨r1, r2, r3, r4, r5⟩ := rig j hjr
      have er : rightOf (tab d i).form.groups j = (y.group j).2 := rfl
      have hbr : ∀ b ∈ someBlock (rs.getD j 0) (256 * (rightOf (tab d i).form.groups j).length), b ∈ own := fun b hb ↦ hent b (List.mem_append_right _ (right_mem hjr hb))
      refine ⟨⟨bk (hld_of (n := 32 * (bufOf P i).groups.2) hnw (hbuf (List.mem_append_right _ (.head _))) (by omega)) (by decide), ?_⟩, ⟨?_, val _ ?_⟩,
        ⟨bk (hld_of (n := 24 * (tab d i).form.groups.length) hnw (fun b hb ↦ hent b (List.mem_append_left _ (List.mem_append_left _ hb))) (by omega)) (by decide), ?_, ?_⟩, hlt hbr, term hbr r4 r5 (hrw j hj) fun z hz ↦ ?_⟩
      · rw [eg]
        exact wn (by rw [show off (off (bufOf P i).groups.1 (32 * j)) 0 = off (bufOf P i).groups.1 (32 * j) from BitVec.add_zero _]; exact wordAt_of_usizeAt g1)
      · rw [eg]; exact f4 _ hg.1
      · rw [eg]; exact f4 _ hg.1
      · exact ww (by rw [show off (off g (24 * j + 8)) 0 = off g (24 * j + 8) from BitVec.add_zero _]; exact r2)
      · exact wn (by rw [off_off]; exact r3)
      · exact hg.2 z (by rw [← eg]; exact hz)
    · have ht : (tblE, reduceNibbles ++ reduceNibbles) ∈ ProverAsm.Bus.X64.Table.ExpandJob.tables := by simp [ProverAsm.Bus.X64.Table.ExpandJob.tables, tblE]
      have ht' := expand_tables _ ht
      have hm : ((Kraken.label! tblE).toBitVec, 32) ∈ inputs c ++ consts := List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, ht', rfl⟩))))
      obtain ⟨⟨b1, b2⟩, -⟩ := he.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 _ ht'
      obtain ⟨z1, z2⟩ := he.ro_seen H k1 hm (Nat.succ_pos 31)
      exact ⟨⟨z1.noWrap, by decide, fun t ht ↦ .inr (.inr ⟨_, hm, inRange_lt' ht⟩)⟩, b2, fun t ht ↦ (z2 _ (inRange_lt' ht)).trans (b1 t ht)⟩
    · exact ⟨lv.2.1, lv.2.2.2.2.1, fun t ht ↦ inRange_lt' ht⟩
    · have := h.align
      show v.toNat % 32 = 0
      omega
  have hC : Coefs y := ⟨fun t ht ↦ (hlw t ht).2, fun j hj t ht ↦ (hrw j hj t ht).2⟩
  have hwl : w < 2 ^ 64 := by have := lv.2.2.2.1; simp only at this; omega
  have eg : (got c r i d).1 = entries (tab d i).form fun t l ↦ ((tab d i).cols.getD t #[]).getD l 0 := by
    unfold got expand
    rw [ite_eq_left h.sm.few]
    rfl
  have ek : (fun t l ↦ ProverAsm.FieldE.kOf (valW c i t l)) = fun t l ↦ ((tab d i).cols.getD t #[]).getD l 0 := by
    funext t l
    obtain ⟨-, e2, -⟩ := tab_facts he h0.words.lt.le h0.run hi
    rw [valW, ProverAsm.FieldE.kOf_lane, e2, colOf]
    simp [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?]
  refine Eventually.of_lift (fun _ _ h ↦ h) (entries_run (tr := fun s Q ↦ Eventually (step1 Host.exe) Q s) (x := x) (y := y) (fun _ _ h ↦ .one (Kraken.Effects.AllAcc.all h)) hpe hgood rfl M rfl rfl hdi hsi hdx hcx h8 hwl fun st a1 a2 a3 a4 a5 a6 a7 ↦ .done _ ⟨a1, a2, ⟨a3, a5⟩, fun a ha ↦ a6 a fun hx ↦ ha hx.symm, a4, fun j hj ↦ ?_⟩)
  refine x8At_iff.2 ⟨_, a7 j hj, fun l hl ↦ ?_⟩
  rw [entF_value hC hj hl, eg]
  exact congrFun (congrFun (congrArg (entries (tab d i).form) ek) j) l

/-- **The state's vectors are written.** -/
theorem small_state {ke : Nat} (he : Entry c) (hp : Placed tableCode k) (hpe : Placed ProverX64V3Clmul.Bus.ExpandClosure2.code ke) (hS : 4000 ≤ c.S) :
    Stretch k 1940 (fun m ↦ SBuf c r i g q rs p v σ' lines P d sp bytes pv m ∧ ValsTo c i m.dmem p (ncols c i)) (At k 1948 (Built c r i g q rs p v σ' lines P d sp bytes pv)) := by
  intro m ⟨h, hv⟩
  have H : HomeC c := he.home (by omega)
  have h0 := h.sm.ent.act.turn
  have hk := h0.keptC H
  let w := widthOf i d
  let own := ownE c i g q rs [(p, 64 * ncols c i), (v, 192 * w)] P d pv
  let kp := ownE c i g q rs [(p, 64 * ncols c i)] P d pv
  have hpm : own.Perm ((v, 192 * w) :: kp) := ownE_two
  have hvo : (v, 192 * w) ∈ own := hpm.mem_iff.mpr (.head _)
  let vs : List (BitVec 64) := [0, v, p, BitVec.ofNat 64 (ncols c i), BitVec.ofNat 64 w]
  have hrs : entCallT.regions (gh c vs) = frameReg c.m0 :: [] := rfl
  have fp := frame_ptr (k := k) (st := ⟨m, Host.addrOf (k + 1940)⟩) H hrs
  have w96 : FW c m 96 (ncols c i) := by have := h.sm.args.cols.2; rwa [(cols_few he h.sm.ent).1] at this
  refine table_walk (st := ⟨m, _⟩) H hk h0.body.rbp hp wEntCall hrs trivial trivial rfl rfl ⟨h.r15, h.sm.rbx.trans (fp 704).symm, trivial⟩ ⟨frame_in H hrs (.of h.sm.buf.1 rfl), frame_in H hrs (.ofNat w96), frame_in H hrs (.ofNat h.cap), trivial⟩ trivial trivial
    (fun _ h ↦ by cases h) (bs := []) rfl rfl ⟨rfl, trivial⟩ (Reaches.refl _) ⟨⟨0, [], depth c.m0 + 8, by decide +kernel, by omega, fun st1 hl1 r1 k1 s1 ↦ ?_⟩, trivial⟩
  have rg := fun {q v} (hx : SState.reg _ q = some v) ↦ tmpl_reg hl1 hx
  have hspec : Spec (Kraken.label! ProverAsm.Bus.X64.Table.Exp.entSym) (fun m1 ↦ m1 = st1.data ∧ CallRule m1) (fun m1 m2 ↦ NativeRustcX64.Saved m1 m2 ∧ SameOutside m1.dmem m2.dmem (fun q ↦ scratch m1 40 q ∨ InRange v (192 * w) q) ∧ m2.df = false ∧
      ∀ j < w, X8At m2.dmem (off v (192 * j)) ((got c r i d).1 j)) := by
    rintro m1 ⟨rfl, hr⟩
    rw [show Kraken.label! ProverAsm.Bus.X64.Table.Exp.entSym = Host.addrOf (ke + 0) from hpe.label (j := 0) rfl]
    exact ent_run he H hpe hS h hv k1 s1 ((rg (q := .rdi) (v := .ptr 0 1496) (by decide +kernel)).trans (fp 1488)) (rg (q := .rsi) (v := .var 21) (by decide +kernel)) (rg (q := .rdx) (v := .var 22) (by decide +kernel))
      (rg (q := .rcx) (v := .var 20) (by decide +kernel)) (rg (q := .r8) (v := .var 23) (by decide +kernel)) hr
  refine pure_step (L := []) (V := fun _ ↦ False) (X := InRange v (192 * w)) (kp := kp) H hspec (show 40 + 3840 + 112 ≤ c.S by omega) k1 hl1.2.2.1 (fun _ hr ↦ ⟨rfl, hr⟩) r1 (fun b hb ↦ hpm.mem_iff.mpr (.tail _ hb)) (fun m2 hq ↦ ⟨hq.1, hq.2.1, hq.2.2.1⟩)
    (fun x hx ↦ .inr (.inr ⟨_, hvo, (List.nodup_cons.mp (hpm.nodup_iff.mp (own_nodup hk))).1, hx⟩)) fun st2 hq k2 a2 _ ↦ ?_
  have s2 : Stay c [] kp st1.data st2.data := .after a2
  have s := (s1.sub fun b hb ↦ hpm.mem_iff.mpr (.tail _ hb)).trans s2 fun _ h ↦ h
  have rr := fun {q : Reg64} (hc : calleeSaved q = true) (hx1 : wEntCall.S0.reg q = some (.reg q)) ↦ (a2.regs q hc).trans (rg hx1)
  have hS := h.sm.stay he H s k2 (fun _ hb ↦ ownE_cons.mem_iff.mpr (.tail _ hb)) (rr (q := .r14) rfl (by decide +kernel)) (rr (q := .r12) rfl (by decide +kernel)) (rr (q := .r13) rfl (by decide +kernel))
    ((((a2.regs .rbx rfl).trans (rg (v := .ptr 0 712) (by decide +kernel))).trans (fp 704)).trans h.sm.rbx.symm)
  exact .done _ (.inl ⟨a2.pc.trans hl1.2.2.2, ⟨hS, s.word (os := [432]) (by decide) (by decide) h.cap, (a2.regs .r15 rfl).trans (rg (v := .var 20) (by decide +kernel)), h.align⟩, hq.2.2.2⟩)

end

end

end

#guard_axioms small_alloc
#guard_axioms ent_run
#guard_axioms small_state

end ProverAsm.Bus.X64.Table.Prove.Msg
