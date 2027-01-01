module

public import ProverAsm.Commit.X64.Rows.WholeSteps
public import ProverAsm.Bus.X64.LayoutTables.Term.Call
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Commit.X64.Rows.WholeCuts
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Rows
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Rows

/-!
# `rows` of a codeword kept whole: one position

`lp_step` copies the row of position `i` with `memcpy`: the room is enough, so neither panic nor growth runs.
`aft_step` goes to the next position, or returns with the vector's three words at the result (`Ret`).
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term
open ProverX64V3Clmul.Ntt.AdditiveNttF64Rows (code)
open ProverX64V3Clmul.Ntt.GatheredRun (mul_ev add_ev sub_ev)

set_option Elab.async false

@[expose] public section

/-- One more row in the buffer. -/
theorem Filled.succ {m0 : MachineData} {w p : BitVec 64} {ps : List Nat} {n i q : Nat} {d d' : DataMem}
    (h : Filled m0 w ps n p i d) (hq : ps.getD i 0 = q)
    (hold : ∀ j < 8 * (i * n), d'.get? (p + BitVec.ofNat 64 j) = d.get? (p + BitVec.ofNat 64 j))
    (hnew : ∀ j < 8 * n, d'.get? (p + BitVec.ofNat 64 (8 * (i * n) + j)) =
      m0.dmem.get? (w + BitVec.ofNat 64 (8 * (q * n) + j))) : Filled m0 w ps n p (i + 1) d' := by
  intro j hj
  rcases Nat.lt_or_ge j (8 * (i * n)) with hlt | hge
  · exact (hold j hlt).trans (h j hlt)
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hge
    have ht : t < 8 * n := by rw [Nat.add_mul] at hj; omega
    have e : 8 * (i * n) = 8 * n * i := by rw [Nat.mul_comm i n, Nat.mul_assoc]
    rw [hnew t ht, srcOf, e, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ht, Nat.add_zero, Nat.mul_add_mod,
      Nat.mod_eq_of_lt ht, hq]

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr N n : Nat} {σ0 : RtState} {ps : List Nat} {xs : List K}
  {w : BitVec 64} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- The sizes in the loop: the row of a position is in the codeword, and the row of its place is in the result. -/
theorem sizes (hW : Whole rt S σ0 N n ps xs w m0) {i : Nat} (hi : i < ps.length) :
    ps[i] * n + n ≤ xs.length ∧ i * n + n ≤ n * ps.length ∧ 8 * xs.length ≤ 2 ^ 64 := by
  have h1 : (ps[i] + 1) * n ≤ 2 ^ N * n := Nat.mul_le_mul_right n (hW.lt _ (List.getElem_mem hi))
  have h2 : (i + 1) * n ≤ ps.length * n := Nat.mul_le_mul_right n hi
  have h3 := hW.words.1
  unfold NoWrap at h3
  rw [Nat.add_mul, Nat.one_mul] at h1 h2
  rw [hW.len, Nat.mul_comm n]
  rw [hW.len] at h3
  exact ⟨h1, h2, by omega⟩

sym_walk wLp := run code jtW cutsW lp.i lp.S

/-- **The row of one position**, by `memcpy`. -/
theorem lp_step (hp : Placed code k) (hcpy : MemcpySpec rt Sr) (hSr : Sr + 608 ≤ S) (hW : Whole rt S σ0 N n ps xs w m0)
    {i : Nat} (hi : i < ps.length)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) lp (AtHead rt σ0 m0 n ps xs.length w i) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) aft
      (Loop rt σ0 m0 n ps xs.length w i (i + 1)) g' st' (rtRel σ0.own)) st := by
  have hS : 608 ≤ S := by omega
  have hC := hW.ctx hS
  have hc : Std lp = true := by decide +kernel
  obtain ⟨⟨hdf, f, h27, h28, h29, hbuf, hfill⟩, h20⟩ := hA.p
  have h22 : g 22 = BitVec.ofNat 64 n := f (22, BitVec.ofNat 64 n) (by simp [fixL])
  have h23 : g 23 = BitVec.ofNat 64 (n * ps.length) := f (23, BitVec.ofNat 64 (n * ps.length)) (by simp [fixL])
  have h25 : g 25 = w := f (25, w) (by simp [fixL])
  have h26 : g 26 = BitVec.ofNat 64 xs.length := f (26, BitVec.ofNat 64 xs.length) (by simp [fixL])
  have hx9 : (reg m0 .r9, 8 * ps.length) ∈ objs ps xs.length w m0 := by simp [objs]
  have hxw : (w, 8 * xs.length) ∈ objs ps xs.length w m0 := by simp [objs]
  have hmine : ∀ u < 8, Mine [] σ0 S m0 (g 20 + BitVec.ofNat 64 u) := fun u hu => by
    rw [h20, off, addr_add]
    exact hW.mine hS hx9 (by show 8 * i + u < 8 * ps.length; omega)
  have hstd := std_cut hW.toArmPre hS hA hc fun _ => ⟨hA.wf.noWrap 6 _ 8 rfl, hmine⟩
  obtain ⟨hz1, hz2, hz3⟩ := sizes hW hi
  have hn0 := hW.n0
  have hsz := hW.size
  -- the values
  have e22 : (Sym.var 22).eval (lp.envAt k g st.data) = BitVec.ofNat 64 n := h22
  have e26 : (Sym.var 26).eval (lp.envAt k g st.data) = BitVec.ofNat 64 xs.length := h26
  have e29 : (Sym.var 29).eval (lp.envAt k g st.data) = BitVec.ofNat 64 (i * n) := h29
  have e8 : (Sym.lit 8).eval (lp.envAt k g st.data) = BitVec.ofNat 64 8 := rfl
  have b6 : (lp.envAt k g st.data).base 6 = off (reg m0 .r9) (8 * i) := h20
  have l6 : (Sym.load 6 0 8).eval (lp.envAt k g st.data) = BitVec.ofNat 64 ps[i] := by
    refine load_usize b6 ?_
    rw [show off (off (reg m0 .r9) (8 * i)) 0 = off (reg m0 .r9) (8 * i) from BitVec.add_zero _]
    exact hW.usize_at hS hA (std_dirty hc) hx9 (by show 8 * i + 8 ≤ 8 * ps.length; omega) (hW.pos i hi)
  have hmul : (Sym.bin .mul .W64 (.load 6 0 8) (.var 22)).eval (lp.envAt k g st.data) = BitVec.ofNat 64 (ps[i] * n) :=
    mul_ev l6 h22
  have hrest : (Sym.bin .sub .W64 (.var 26) (.bin .mul .W64 (.load 6 0 8) (.var 22))).eval (lp.envAt k g st.data) =
      BitVec.ofNat 64 (xs.length - ps[i] * n) := sub_ev h26 hmul (by omega)
  have hroom : (Sym.bin .sub .W64 (.var 23) (.var 29)).eval (lp.envAt k g st.data) =
      BitVec.ofNat 64 (n * ps.length - i * n) := sub_ev h23 h29 (by omega)
  refine At2.walk hp hA (cuts := cutsW) (jt := jtW) wLp ⟨trivial, trivial, trivial, rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨_, hc1, _⟩ => ?_, fun st1 ⟨_, hc1, _⟩ => ?_, fun st1 ⟨_, hc1, _⟩ => ?_, fun st1 ⟨hm, _, hpc⟩ => ?_,
    trivial⟩
  · have h : (SBool.cmp .ult .W64 (.var 26) (.bin .mul .W64 (.load 6 0 8) (.var 22))).eval (lp.envAt k g st.data) =
        true := hc1.1
    rw [ult_ev e26 hmul (by omega) (by omega), decide_eq_true_eq] at h
    omega
  · exact (not_above e22 hrest (by omega) (by omega) (by omega) hc1.1).elim
  · exact (not_above e22 hroom (by omega) (by omega) (by omega) hc1.1).elim
  -- the copy
  have hok : callOk2 [] [] [] lp aft 6 wLp.S3 [(0, 0, 608)] [] [] = true := by decide +kernel
  have hw := callOk2_within hok
  have hk1 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  obtain ⟨⟨hp0, hp8, σ, hrt1, hlive, hnb⟩, hsame⟩ := buf_leaf hC hA hstd hc hm hw (by decide +kernel) hbuf
  have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 608 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
    exact (hstd.ptr 0).trans (BitVec.add_zero _)
  have hrdi : reg st1.data .rdi = g 24 + BitVec.ofNat 64 (8 * (i * n)) := by
    rw [show reg st1.data .rdi = _ from hm.regs .rdi (.bin .add .W64 (.var 24) (.bin .mul .W64 (.var 29) (.lit 8))) rfl]
    show BinOp.apply .add .W64 (g 24) ((Sym.bin .mul .W64 (.var 29) (.lit 8)).eval (lp.envAt k g st.data)) = _
    rw [mul_ev e29 e8, ProverX64V3Clmul.Trace.add_apply, Nat.mul_comm (i * n)]
  have hrsi : reg st1.data .rsi = w + BitVec.ofNat 64 (8 * (ps[i] * n)) := by
    rw [show reg st1.data .rsi = _ from hm.regs .rsi (.bin .add .W64 (.var 25)
      (.bin .mul .W64 (.bin .mul .W64 (.load 6 0 8) (.var 22)) (.lit 8))) rfl]
    show BinOp.apply .add .W64 (g 25) ((Sym.bin .mul .W64 (.bin .mul .W64 (.load 6 0 8) (.var 22)) (.lit 8)).eval
      (lp.envAt k g st.data)) = _
    rw [mul_ev hmul e8, ProverX64V3Clmul.Trace.add_apply, h25, Nat.mul_comm (ps[i] * n)]
  have hrdx : (reg st1.data .rdx).toNat = 8 * n := by
    rw [show reg st1.data .rdx = _ from hm.regs .rdx (.bin .mul .W64 (.var 22) (.lit 8)) rfl,
      mul_ev e22 e8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  have hdst := NewBlk.sub hnb (o := 8 * (i * n)) (n' := 8 * n) (by omega) (by omega)
  have hsb : ∀ j < 8 * n, Mine [] σ0 S m0 (w + BitVec.ofNat 64 (8 * (ps[i] * n)) + BitVec.ofNat 64 j) := fun j hj => by
    rw [addr_add]
    exact hW.mine hS hxw (by show 8 * (ps[i] * n) + j < 8 * xs.length; omega)
  have hsrc : ∀ j < 8 * n, st1.data.dmem.get? (w + BitVec.ofNat 64 (8 * (ps[i] * n)) + BitVec.ofNat 64 j) =
      m0.dmem.get? (w + BitVec.ofNat 64 (8 * (ps[i] * n)) + BitVec.ofNat 64 j) := fun j hj =>
    mine_leaf hC hA (std_dirty hc) hm hw (by decide +kernel) (hsb j hj)
  have hsnw : NoWrap (w + BitVec.ofNat 64 (8 * (ps[i] * n))) (8 * n) :=
    NoWrap.shift hW.words.1 (by omega) (by omega)
  have hfrm : ∀ j < 8, (m0.dmem.get? (rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 j)).isSome ∧
      ¬σ0.own (rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 j) := fun j hj =>
    ⟨(frame_ok hC (frame_in hC (j := j) (by omega)).1 (frame_in hC (j := j) (by omega)).2).1,
      (frame_ok hC (frame_in hC (j := j) (by omega)).1 (frame_in hC (j := j) (by omega)).2).2.1⟩
  -- the library's fixed bytes: the runtime's at `σ`, none in the row's slots or the callee's stack
  have hrule : DataRule rt (CopyMem Sr st1.data) st1.data :=
    DataRule.of_inv (CallRule.of_sub hW.al hrsp (by decide) ((df_leaf hm).trans hdf)) hrt1.1.1 fun q hq ho =>
      hq.elim
        (fun hq => by
          rw [hrdi, hrdx] at hq
          obtain ⟨j, hj, rfl⟩ := InRange.exists hq
          exact (hdst.2.2 j hj).2 ho)
        fun hq => by
          obtain ⟨hm', hn'⟩ := stack_ok hC (callee_stack hC hSr hrsp hq).1
          rcases hrt1.2 q ho with h | h
          · exact hn' h
          · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm'; cases hm'
  have hPc : MemcpyPre st1.data ∧ StackOk st1.data Sr ∧ DataRule rt (CopyMem Sr st1.data) st1.data := by
    refine ⟨?_, callee_stackOk_rt hC hSr hrsp hk1, hrule⟩
    simp only [MemcpyPre, hrdi, hrsi, hrdx]
    refine ⟨callee_stackOk_rt hC (by omega) hrsp hk1, hdst.1, fun j hj => by rw [hsrc j hj]; exact (hsb j hj).1,
      hdst.2.1, hsnw, Term.apart_of_new (by omega) (fun j hj => (hdst.2.2 j hj).1) (by omega)
        fun j hj => ⟨(hsb j hj).1, (hsb j hj).2.1⟩, ?_⟩
    rw [hrsp]
    exact Term.apart_of_new (by omega) (fun j hj => (hdst.2.2 j hj).1) (by decide) hfrm
  have hdb : ∀ a, InRange (g 24 + BitVec.ofNat 64 (8 * (i * n))) (8 * n) a →
      ∃ j < 8 * n, a = g 24 + BitVec.ofNat 64 (8 * (i * n)) + BitVec.ofNat 64 j := fun a ha => InRange.exists ha
  refine Eventually.mono (At2.call hA hm hpc hcpy hPc rfl (σ := []) (res := []) (resM := []) (p := 6)
    (lim := [(0, 0, 608)]) (clim := []) (cp := [])
    (Rc := fun a => scratch st1.data Sr a ∨ InRange (g 24 + BitVec.ofNat 64 (8 * (i * n))) (8 * n) a) hok ?_)
    fun st2 h => ⟨_, h⟩
  intro st2 ⟨⟨⟨dd, ⟨_, hby, hsa, hsv⟩, hsd⟩, hkept⟩, hdf2⟩
  dsimp only at hby hsa
  rw [hrdi, hrsi, hrdx] at hby
  rw [hrdi, hrdx] at hsa
  have hfr : SameOutside st1.data.dmem st2.data.dmem
      (fun a => scratch st1.data Sr a ∨ InRange (g 24 + BitVec.ofNat 64 (8 * (i * n))) (8 * n) a) :=
    fun a ha => (hsd a fun hs => ha (.inl hs)).trans (hsa a fun ht => ha (.inr ht))
  have hrt2 : RtOk rt σ0 m0 σ st2.data := hrt1.frame hfr hkept
    (HoleKept.of_sameOutside hfr fun a ha => ha.elim
      (fun hs => by
        obtain ⟨hm', hn'⟩ := stack_ok hC (callee_out hC hSr hrsp hs).2.2
        exact hk1.getRt hn' hm')
      fun hr => by
        obtain ⟨j, hj, rfl⟩ := hdb a hr
        exact hdst.1 j hj)
    (fun a ha ho => ha.elim
      (fun hs => by
        obtain ⟨hm', hn'⟩ := stack_ok hC (callee_out hC hSr hrsp hs).2.2
        rcases hrt1.2 a ho with h | h
        · exact hn' h
        · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm'; cases hm')
      fun hr => by
        obtain ⟨j, hj, rfl⟩ := hdb a hr
        exact (hdst.2.2 j hj).2 ho)
    (fun l hl t ht hr => hr.elim
      (fun hs => hC.got l hl t ht (callee_out hC hSr hrsp hs).2.2)
      fun hr => by
        obtain ⟨j, hj, he⟩ := hdb _ hr
        rw [addr_add] at he
        exact blk_not_got (hrt1.1.2.2.2.1 _ (by rw [hlive]; exact List.mem_cons_self)) (n := 8 * (n * ps.length))
          (by omega) (j := 8 * (i * n) + j) (by omega) hl ht he.symm)
  -- a byte of the buffer is not the callee's stack
  have hns : ∀ j < 8 * (n * ps.length), ¬scratch st1.data Sr (g 24 + BitVec.ofNat 64 j) := fun j hj hs =>
    newBlk_not_stack hC hnb hj (callee_out hC hSr hrsp hs).2.2
  refine ⟨⟨hfr.mono fun a ha => .inr (.inl ha),
      fun a ha => ha.elim (fun h => .inl (callee_out hC hSr hrsp h).1) fun h => ?_,
      fun r b sz hr j hj hrc => ?_, hkept.toRel, hsv.1⟩,
    (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
    (fun q hq => by cases hq),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) (by decide +kernel) h))
      (fun h => .inr (.inl h)),
    hdf2, f, h27, h28, h29, ⟨hp0, hp8, σ, hrt2, hlive, hnb.kept hkept⟩, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := hdb a h
    exact (hdst.2.2 j hj).1.elim (fun h => .inl (.inl h)) .inr
  · rcases hrc with h | h
    · exact scratch_miss hC hSr hstd hrsp
        (no_region (Q := fun b z => ∀ u < z, ¬scratchRet m0 S (b + BitVec.ofNat 64 u)) hc) hr hj h
    · obtain ⟨u, hu, he⟩ := hdb _ h
      have hr7 : r < 7 := by
        rcases Nat.lt_or_ge r 7 with h | h
        · exact h
        · exact (no_region (Q := fun _ _ => False) hc r h b sz hr).elim
      obtain ⟨-, hok⟩ := reg0_ok hC hstd hr7 hr
      have hb := (hdst.2.2 u hu).1
      rw [← he] at hb
      rcases hb with h' | h'
      · exact (hok j hj).2 h'
      · have := (hok j hj).1
        unfold Unm at h'
        rw [Option.isNone_iff_eq_none.mp h'] at this
        cases this
  · refine Filled.succ (p := g 24) (d := st.data.dmem) hfill
      (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some])
      (fun j hj => ?_) fun j hj => ?_
    · refine (hfr _ fun h => ?_).trans (hsame j (by omega))
      rcases h with h | h
      · exact hns j (by omega) h
      · obtain ⟨u, hu, he⟩ := hdb _ h
        have h1 := hnb.2.1
        unfold NoWrap at h1
        rw [addr_add] at he
        have := congrArg BitVec.toNat he
        rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
        omega
    · have h1 := hby j (by simp only [NativeRustcX64.bytesOf, List.length_map, List.length_range]; exact hj)
      simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range] at h1
      rw [← addr_add, ← addr_add]
      refine (hsd _ fun h => ?_).trans ?_
      · rw [addr_add] at h
        exact hns _ (by omega) h
      · refine h1.trans ?_
        rw [hsrc j hj]
        obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hsb j hj).1
        rw [hv]
        rfl

/-! ## The next position, or the return -/

/-- **At the return**: the vector's words at the result, the whole buffer filled. -/
structure Ret (rt : Runtime) (S : Nat) (σ0 : RtState) (n : Nat) (ps : List Nat) (w : BitVec 64) (m0 : MachineData)
    (st : MachineState) : Prop where
  pc : st.pc = retOf m0
  rsp : rspOf st.data = rspOf m0 + 8#64
  saved : SavedRel (rtRel σ0.own) m0 st.data
  df : st.data.df = false
  same : SameOutside m0.dmem st.data.dmem (fun a => σ0.own a ∨ scratch m0 S a ∨ InRange (reg m0 .rdi) 24 a ∨
    InRegions [] a ∨ (m0.dmem.get? a).isNone)
  buf : ∃ p, Buf1 rt σ0 m0 (n * ps.length) p st.data ∧ Filled m0 w ps n p ps.length st.data.dmem ∧
    UsizeAt st.data.dmem (reg m0 .rdi) (n * ps.length) ∧ UsizeAt st.data.dmem (off (reg m0 .rdi) 8) p.toNat ∧
    UsizeAt st.data.dmem (off (reg m0 .rdi) 16) (n * ps.length)

sym_walk wAft := run code jtW cutsW aft.i aft.S

/-- **After `memcpy`**: the next position, or the return. -/
theorem aft_step (hp : Placed code k) (hS : 608 ≤ S) (hW : Whole rt S σ0 N n ps xs w m0) {i : Nat}
    (hi : i < ps.length)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) aft (Loop rt σ0 m0 n ps xs.length w i (i + 1)) g st
      (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' => (i + 1 = ps.length ∧ Ret rt S σ0 n ps w m0 st') ∨
      (i + 1 < ps.length ∧ ∃ g', At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) lp
        (AtHead rt σ0 m0 n ps xs.length w (i + 1)) g' st' (rtRel σ0.own))) st := by
  have hC := hW.ctx hS
  have hc : Std aft = true := by decide +kernel
  have hstd := std_cut hW.toArmPre hS hA hc fun h => absurd h (by decide)
  obtain ⟨hdf, f, h27, h28, h29, hbuf, hfill⟩ := hA.p
  have h22 : g 22 = BitVec.ofNat 64 n := f (22, BitVec.ofNat 64 n) (by simp [fixL])
  have h23 : g 23 = BitVec.ofNat 64 (n * ps.length) := f (23, BitVec.ofNat 64 (n * ps.length)) (by simp [fixL])
  have hx1 : (reg m0 .rdi, 24) ∈ objs ps xs.length w m0 := by simp [objs]
  have hnwR := (hW.apart _ hx1).1.1
  have hcl := hW.cnt_lt
  have e27 : (Sym.var 27).eval (aft.envAt k g st.data) = BitVec.ofNat 64 (8 * ps.length) := h27
  have e28 : (Sym.bin .add .W64 (.lit 8) (.var 28)).eval (aft.envAt k g st.data) = BitVec.ofNat 64 (8 * (i + 1)) := by
    refine (add_ev (env := aft.envAt k g st.data) (a := .lit 8) (b := .var 28) (m := 8) (n := 8 * i) rfl h28).trans ?_
    rw [Nat.add_comm, Nat.mul_add]
  have e29 : (Sym.bin .add .W64 (.var 22) (.var 29)).eval (aft.envAt k g st.data) = BitVec.ofNat 64 ((i + 1) * n) := by
    refine (add_ev (env := aft.envAt k g st.data) (a := .var 22) (b := .var 29) (m := n) (n := i * n)
      h22 h29).trans ?_
    rw [Nat.add_comm, Nat.add_mul, Nat.one_mul]
  refine At2.walk hp hA (cuts := cutsW) (jt := jtW) wAft ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, hc1, hpc⟩ => ?_, fun st1 ⟨hm, hc1, hpc⟩ => ?_, trivial⟩
  · have hne : (!(SBool.cmp .eq .W64 (.var 27) (.bin .add .W64 (.lit 8) (.var 28))).eval (aft.envAt k g st.data)) =
        true := hc1.1
    rw [eq_ev e27 e28 hcl (by omega), Bool.not_eq_true', decide_eq_false_iff_not] at hne
    have hok : edgeOk2 [(20, .bin .add .W64 (.var 9) (.bin .add .W64 (.lit 8) (.var 28))),
        (28, .bin .add .W64 (.lit 8) (.var 28)), (29, .bin .add .W64 (.var 22) (.var 29))] aft lp 6 wAft.S0
        [(0, 0, 608)] = true := by decide +kernel
    obtain ⟨hb, hsame⟩ := buf_leaf hC hA hstd hc hm (edgeOk2_within hok) (by decide +kernel) hbuf
    refine .done _ (.inr ⟨by omega, _, to_head hW.toArmPre hS hA hc hm hpc hok (by decide +kernel) (by decide +kernel)
      (by omega) rfl rfl rfl ?_ ⟨(df_leaf hm).trans hdf, fun p hp => ?_, h27, e28, e29, hb, fun j hj => ?_⟩⟩)
    · show BinOp.apply .add .W64 (g 9) ((Sym.bin .add .W64 (.lit 8) (.var 28)).eval (aft.envAt k g st.data)) = _
      rw [e28, ProverX64V3Clmul.Trace.add_apply, show g 9 = reg m0 .r9 from hA.fixed.regs .r9]
    · have := f p hp
      simp only [fixL, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;> exact this
    · have := (sizes hW hi).2.1
      refine (hsame j ?_).trans (hfill j hj)
      rw [Nat.add_mul, Nat.one_mul] at hj
      omega
  · have heq : (!(SBool.cmp .eq .W64 (.var 27) (.bin .add .W64 (.lit 8) (.var 28))).eval (aft.envAt k g st.data)) =
        false := hc1.1
    rw [eq_ev e27 e28 hcl (by omega), Bool.not_eq_false', decide_eq_true_eq] at heq
    have hlast : i + 1 = ps.length := by omega
    have hex : exitOk 608 aft.toCut wAft.S1 (.var 16) [(0, 0, 608), (1, 0, 24)] = true := by decide +kernel
    have hw : writesWithin wAft.S1 [(0, 0, 608), (1, 0, 24)] = true := by decide +kernel
    obtain ⟨e1, e2, e3, e4⟩ := hA.exit hm hpc hex
    obtain ⟨hb, hsame⟩ := buf_leaf hC hA hstd hc hm hw (by decide +kernel) hbuf
    have hr1 : (aft.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 24) := region_eq hA hc (by decide)
    have w0 := usize_leaf (off := 0) (v := .var 23) hm hr1 (by decide) (wrote_spec (by decide +kernel))
    have w8 := usize_leaf (off := 8) (v := .var 24) hm hr1 (by decide) (wrote_spec (by decide +kernel))
    have w16 := usize_leaf (off := 16) (v := .bin .add .W64 (.var 22) (.var 29)) hm hr1 (by decide)
      (wrote_spec (by decide +kernel))
    have hsz := hW.size
    have hto : (BitVec.ofNat 64 (n * ps.length)).toNat = n * ps.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.add_zero, show (Sym.var 23).eval (aft.envAt k g st.data) = g 23 from rfl, h23, hto] at w0
    rw [e29, hlast, Nat.mul_comm, hto] at w16
    refine .done _ (.inl ⟨hlast, e1, e2, e3, (df_leaf hm).trans hdf,
      exit_frame (R := InRange (reg m0 .rdi) 24) hC hA hstd (fun r hr b z hb j hj => ?_)
        (lim := [(0, 0, 608), (1, 0, 24)]) (by decide +kernel) e4,
      g 24, hb, fun j hj => ?_, w0, w8, w16⟩)
    · obtain rfl := List.mem_singleton.mp hr
      rw [region_eq hA hc (by decide)] at hb
      cases hb
      exact (inRange_iff hnwR).mpr (range_of_addr hnwR hj)
    · rw [hlast] at hfill
      exact (hsame j (by rw [Nat.mul_comm n]; exact hj)).trans (hfill j hj)

/-- **The loop**, from any position that is left. -/
theorem loop_run (hp : Placed code k) (hcpy : MemcpySpec rt Sr) (hSr : Sr + 608 ≤ S)
    (hW : Whole rt S σ0 N n ps xs w m0) : ∀ r i, i + r + 1 = ps.length → ∀ g st,
      At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) lp (AtHead rt σ0 m0 n ps xs.length w i) g st (rtRel σ0.own) →
      Eventually (step1 Host.exe) (Ret rt S σ0 n ps w m0) st
  | r, i, h, g, st, hA => by
    refine Eventually.bind (lp_step hp hcpy hSr hW (i := i) (by omega) hA) fun st1 ⟨g1, h1⟩ => ?_
    refine Eventually.bind (aft_step hp (by omega) hW (i := i) (by omega) h1) fun st2 h2 => ?_
    rcases h2 with ⟨-, h2⟩ | ⟨hlt, g2, h2⟩
    · exact .done _ h2
    · match r, h with
      | 0, h => omega
      | r + 1, h => exact loop_run hp hcpy hSr hW r (i + 1) (by omega) g2 st2 h2

/-- **The arm, from the entry to the return.** -/
theorem whole_run (hp : Placed code k) (hmal : MallocSpec rt Sr) (hcpy : MemcpySpec rt Sr) (hSr : Sr + 608 ≤ S)
    (hW : Whole rt S σ0 N n ps xs w m0) :
    Eventually (step1 Host.exe) (fun st => Ret rt S σ0 n ps w m0 st ∨ AllocAbort st) ⟨m0, Host.addrOf k⟩ := by
  have hS : 608 ≤ S := by omega
  have hp0 := hW.ps0
  refine Eventually.bind (arg_step hp hW hS) fun st h => ?_
  obtain h | ⟨g, h⟩ := h
  · exact .done _ (.inr h)
  refine Eventually.bind (siz_step hp hmal hSr hW h) fun st1 ⟨g1, h1⟩ => ?_
  refine Eventually.bind (post_step hp hW hS h1) fun st2 h2 => ?_
  obtain h2 | ⟨g2, h2⟩ := h2
  · exact .done _ (.inr h2)
  · exact Eventually.mono (loop_run hp hcpy hSr hW (ps.length - 1) 0 (by omega) g2 st2 h2) fun _ h => .inl h

end

end

end ProverAsm.Commit.X64.Rows
