module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.Spread.Pop
public import ProverX64V3Clmul.Runtime.Ghost.Fns
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `Segment::spread` (x86-64): the entry, the free of a pass's links, the end

- `entry_step`: from the entry, `malloc(4)` for the stack and the pop with the stack `[c]`; without
  memory, `handle_alloc_error`, an allocation failure.
- `free_step`: after a pass's cells (`241`), the moved `Vec`'s block freed, back at the head.
- `done_step`: from the head with an empty stack, the stack's block freed by a tail call of `free`,
  or `ret`: the call's end `Fin`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Spread

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegmentSpread (code)
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt)
open ProverX64V3Clmul.Execute.Links (OkAt)
open ProverX64V3Clmul.Execute.SegWalk.Callee (OIn)
open ProverX64V3Clmul.Execute.SegWalk.ReadK (walk_exp)
open ProverX64V3Clmul.Execute.WalkMem.Spread (got_pc eval_load8 eval_eq_lit not_mem_erase_self
  VecHdr.block_of_ne VecHdr.block_of_eq word_written4 trunc32_toNat)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **The call's end** with the machine `s'`. -/
def Fin [Host] (c : SCtx) (s' : SegMem GPow) (st : MachineState) : Prop :=
  st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧
    SegCallPost c.rt c.T c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb s' (fun _ ↦ False)
      (fun _ _ ↦ True) c.m0 st.data

end

public section

section
variable [Host] {c : SCtx} {x : St} {tmp : List Region} {m m' : MachineData}
  {rt : Runtime} {S : Nat} {σ σ' : RtState}

/-- An `RtPostRel` with an equivalent gift and release. -/
theorem rtPost_gift {G G' R R' : BitVec 64 → Prop} (h : RtPostRel rt S σ σ' G R m m') (e : ∀ q, G q ↔ G' q)
    (e' : ∀ q, R q ↔ R' q) : RtPostRel rt S σ σ' G' R' m m' := by
  rwa [show G = G' from funext fun q ↦ propext (e q), show R = R' from funext fun q ↦ propext (e' q)] at h

omit [Host] in
/-- One region's bytes. -/
theorem inRegions_one {r : Region} {q : BitVec 64} : InRegions [r] q ↔ InRange r.1 r.2 q :=
  ⟨fun ⟨b, hb, hq⟩ ↦ by rwa [List.mem_singleton.1 hb] at hq, fun h ↦ ⟨r, List.mem_singleton_self _, h⟩⟩

/-- **The runtime's precondition**, RSP the frame's base or the entry's. -/
theorem SInv.rtPre (h : SInv c x tmp m) (P : c.Pre) (hr : rspOf m = c.F ∨ rspOf m = c.R) :
    RtPre c.rt c.S x.σ m := by
  obtain ⟨hsub, -⟩ := P.sub hr
  have h1 := P.F_toNat
  have h2 := P.T_le
  have h3 := P.R_top
  unfold SCtx.T at h2
  obtain ⟨-, hinv, hla, -, hgs, -⟩ := (h.onTop P).rt
  have hs : c.S ≤ (rspOf m).toNat ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 := by
    rcases hr with hr | hr <;> rw [hr] <;> omega
  refine ⟨⟨hs.1, hs.2, fun i hi ↦ ?_⟩, hinv, hla, fun p hp ↦ (h.off P (.inl (hsub p hp))).2.1, hgs,
    fun l hl i hi hp ↦ P.call.rt.2.2.2.2.2 l hl i hi (hsub _ hp)⟩
  exact (h.off P (.inl (hsub _ (Hints.inRange_off0 hi)))).1

/-- **`free` of the blocks `os`**, one block, of `spread`'s own. -/
theorem SInv.freed (h : SInv c x tmp m) (P : c.Pre) (hr : rspOf m = c.F ∨ rspOf m = c.R)
    {o : Region} {rest : List Region} (htmp : tmp.Perm (o :: rest))
    (hF : RtPostRel c.rt c.S x.σ σ' (InRange o.1 o.2) (InRange o.1 o.2) m m')
    (hl : σ'.live = x.σ.live.erase o) (hhole : HoleKept m m') (hdf : m'.df = false) :
    SInv c { x with σ := σ' } rest m' ∧
      ∀ q, (scratchRet c.m0 c.T q ∧ ¬ scratch m c.S q) ∨ InRegions rest q →
        m'.dmem.get? q = m.dmem.get? q := by
  have ho : o ∈ tmp := htmp.mem_iff.2 List.mem_cons_self
  have hnd := not_mem_erase_self h.la.2.1 (h.pos o ho)
  have hp : RtPostRel c.rt c.S x.σ σ' (fun q ↦ False ∨ InRegions [o] q) (InRegions [o]) m m' :=
    rtPost_gift hF (fun q ↦ by rw [false_or, inRegions_one]) fun q ↦ inRegions_one.symm
  obtain ⟨h1, h2⟩ := h.rt P hr (os := [o]) (ns := []) (slot := fun _ ↦ False) htmp hp
    (fun _ h ↦ h.elim) (fun b ↦ by
      rw [hl]
      by_cases hb : b = o
      · subst hb; simp [hnd]
      · simp [List.mem_erase_of_ne hb, hb]) (fun _ hb ↦ absurd hb List.not_mem_nil) List.Pairwise.nil
    hhole hdf
  exact ⟨h1, fun q hq ↦ h2 q (hq.imp_left fun h ↦ ⟨h.1, h.2, id⟩)⟩

omit [Host] in
/-- A frame's byte past the locals is the caller's. -/
theorem SCtx.F_160 (c : SCtx) (i : Nat) :
    c.F + BitVec.ofNat 64 (160 + i) = c.R + BitVec.ofNat 64 i := by
  unfold SCtx.F
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]

/-- **The return address loaded** from the frame. -/
theorem SInv.load_ret (h : SInv c x tmp m) (P : c.Pre) {env : Env} (hb0 : env.base 0 = c.F)
    (hm : env.mem0 = m.dmem) : Int64.ofBitVec ((Sym.load 0 160 8).eval env) = retOf c.m0 := by
  have hT := P.T_le
  have htop := P.R_top
  have hget : ∀ j < 8, c.m0.dmem.get? (rspOf c.m0 + BitVec.ofNat 64 j) =
      some ((c.m0.dmem.get? (rspOf c.m0 + BitVec.ofNat 64 j)).getD 0) := fun j hj ↦ by
    have hN : (c.R + BitVec.ofNat 64 j).toNat = c.R.toNat + j := toNat_add_of_lt (by omega)
    have : (c.m0.dmem.get? (rspOf c.m0 + BitVec.ofNat 64 j)).isSome :=
      (P.stack0 (p := c.R + BitVec.ofNat 64 j) (by rw [P.stack_iff, hN]; omega)).1
    revert this
    cases c.m0.dmem.get? (rspOf c.m0 + BitVec.ofNat 64 j) <;> simp
  show Int64.ofBitVec (env.load 0 160 8) = _
  rw [retOf, loadInt_of_get? _ _ 8 _ hget, Option.getD_some]
  unfold Env.load
  congr 3
  apply List.map_congr_left
  intro j hj
  rw [List.mem_range] at hj
  rw [hb0, hm, c.F_160, h.ret_same P hj]

/-- **The pushed registers, popped**, are the entry's. -/
theorem pops {env : Env} {b0 : Bool} {o0 : Int} {ks : List Reg64} {vr : List (RegMm × List Sym)}
    {rv : List (Reg64 × Sym)} {W : List Write} {S : SState} {st' : MachineData}
    (O : OkAt env b0 o0 ks vr rv W S st') (hb0 : env.base 0 = c.F) (hfix : Fix c env.mem0)
    (hrv : ∀ p ∈ popped, p ∈ rv) : ∀ r, calleeSaved r = true → reg st' r = reg c.m0 r := by
  have pop : ∀ r o, (r, Sym.load 0 o 8) ∈ popped → (o, (reg c.m0 r).toNat) ∈ c.fix →
      reg st' r = reg c.m0 r := fun r o h1 h2 ↦
    (O.rv _ (hrv _ h1)).trans ((fw_load hb0 (hfix _ h2)).trans (ofNat_toNat _))
  intro r hr
  cases r
  all_goals first
    | exact absurd hr (by decide)
    | (refine pop _ 112 ?_ ?_ <;> simp [popped, SCtx.fix]; done)
    | (refine pop _ 120 ?_ ?_ <;> simp [popped, SCtx.fix]; done)
    | (refine pop _ 128 ?_ ?_ <;> simp [popped, SCtx.fix]; done)
    | (refine pop _ 136 ?_ ?_ <;> simp [popped, SCtx.fix]; done)
    | (refine pop _ 144 ?_ ?_ <;> simp [popped, SCtx.fix]; done)
    | (refine pop _ 152 ?_ ?_ <;> simp [popped, SCtx.fix])

end

variable [Host] {c : SCtx} {k : Nat} {s : SegMem GPow} {todo : List Nat}

/-! ## The runtime's calls -/

/-- **`malloc` from the body.** -/
theorem malloc_step (hE : c.E.Ok) (hS : c.E.rt.budget ≤ c.S) {σ : RtState} {st : MachineState} {R : MachineState → Prop}
    (hpc : st.pc = Kraken.label! "malloc") (hpre : RtPre c.rt c.S σ st.data) (h0 : 0 < (reg st.data .rdi).toNat) (hdf : CallRule st.data)
    (hstk : c.E.OnStk c.S st.data)
    (cont : ∀ st' σ', st'.pc = retOf st.data → rspOf st'.data = rspOf st.data + 8#64 → st'.data.df = false →
      Allocated c.rt c.S σ σ' st.data st'.data (reg st'.data .rax) (reg st.data .rdi).toNat (MallocAligned (reg st.data .rdi).toNat) Host.refuses →
      Eventually c.E.tr R st') : Eventually c.E.tr R st := by
  obtain ⟨m, pc⟩ := st
  subst hpc
  exact Eventually.bindR (hE.malloc c.S hS σ m ⟨⟨hpre, h0, hdf⟩, hstk⟩) fun st' ⟨h1, h2, ⟨σ', h3⟩, h4⟩ ↦ cont st' σ' h1 h2 h4 h3

/-- **`free` of a block of `spread`'s own**, RSP the frame's base or the entry's. -/
theorem SInv.free_step {x : St} {tmp : List Region} {st : MachineState} (h : SInv c x tmp st.data) (P : c.Pre) (hE : c.E.Ok)
    (hS : c.E.rt.budget ≤ c.S) (hr : rspOf st.data = c.F ∨ rspOf st.data = c.R) {R : MachineState → Prop} {o : Region} {rest : List Region}
    (htmp : tmp.Perm (o :: rest)) (hpc : st.pc = Kraken.label! "free") (hdi : reg st.data .rdi = o.1)
    (cont : ∀ (st' : MachineState) σ', st'.pc = retOf st.data → rspOf st'.data = rspOf st.data + 8#64 →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → SInv c { x with σ := σ' } rest st'.data →
      (∀ q, (scratchRet c.m0 c.T q ∧ ¬ scratch st.data c.S q) ∨ InRegions rest q → st'.data.dmem.get? q = st.data.dmem.get? q) →
      Eventually c.E.tr R st') : Eventually c.E.tr R st := by
  obtain ⟨hsub, -⟩ := P.sub hr
  have ho : o ∈ tmp := htmp.mem_iff.2 List.mem_cons_self
  have hl : (reg st.data .rdi, o.2) ∈ x.σ.live := by rw [hdi]; exact h.live (List.mem_append_right _ ho)
  have hin : ∀ {q}, InRange (reg st.data .rdi) o.2 q → InRegions tmp q := fun hq ↦ ⟨o, ho, by rwa [hdi] at hq⟩
  have hne : reg st.data .rdi ≠ 0 := (h.la.2.2 _ hl).2.2.1
  obtain ⟨m, pc⟩ := st
  subst hpc
  refine Eventually.bindR (hE.free c.S hS x.σ o.2 m ⟨⟨h.rtPre P hr, hl, fun i hi hs ↦ h.tmp_stack P (hin (Hints.inRange_off0 hi)) (hsub _ hs), (.of (by
      have hal : c.R.toNat % 16 = 8 := P.call.align
      have h1 := P.F_toNat
      have h2 := P.T_le
      unfold SCtx.T at h2
      rcases hr with hr | hr <;> rw [hr] <;> omega) h.df),
    fun q hq ↦ h.tmp_thaw P (hin hq)⟩, fun q hq ↦ P.acc.seg.stk q (hsub q hq)⟩) fun st' ⟨h1, h2, ⟨σ', h3, h4⟩, h5⟩ ↦ ?_
  rcases h3 with ⟨h0, -⟩ | ⟨-, hF, hl'⟩
  · exact absurd h0 hne
  rw [hdi] at hF hl'
  obtain ⟨I2, hag⟩ := h.freed P hr htmp hF hl' h4 h5
  exact cont st' σ' h1 h2 hF.1.1 I2 hag

/-! ## The entry -/

/-- **The entry**: the pop with the stack `[c]`, or an allocation failure. -/
theorem entry_step (P : c.Pre) (hE : c.E.Ok) (hp : Placed code k) (hS : c.E.rt.budget ≤ c.S) :
    Eventually c.E.tr (fun st ↦ AtTop c k c.s [u32Arg c.m0 .rsi] st ∨ AtAllocFailure st ∧ AbortStop st ∧ Host.refuses)
      ⟨c.m0, Host.addrOf (k + 0)⟩ := by
  have hgot : "malloc" ∈ runtimeSyms := by decide
  have I0 := P.sinv0
  obtain ⟨hgw, -⟩ := I0.step.frame.2.2.2.2.2.1.1 _ hgot
  let env := senv c.F c.sa c.vp c.m0 [(gotAddr "malloc", 8)] [1, 3] (Host.addrOf (k + 13)).toBitVec
  have hwf : env.WFRo := I0.wf1 P (I0.offGot P hgot) (absurd (by simp))
  have hin : OIn c.E env := P.env_in (P.gotE hgot (by decide) (by simp))
  have h0 : env.regions[0]? = some (c.F, frameBytes) := rfl
  have hb0 : env.base 0 = c.F := senv_base0
  have hm0 : Match env entS c.m0 := by
    refine (((match_ofMachine_ro (m := c.m0) (regions := [(c.F, frameBytes), (c.sa, segBytes),
      (c.vp, 24), (gotAddr "malloc", 8)]) (ro := [2, 1, 3]) (vars := fun _ ↦ 0)
      (ret := (Host.addrOf (k + 13)).toBitVec) (sregions := [frameBytes, 272, 24, 8])
      (known := [(.rsp, .ptr 0 160), (.rdi, .ptr 1 0), (.rdx, .ptr 2 0)])
      (labels := [(gotLabel "malloc", 3)]) (bounds := []) (aliases := []) ⟨rfl, rfl, rfl, rfl, trivial⟩
      ⟨?_, ?_, ?_, trivial⟩ ⟨rfl, trivial⟩ trivial trivial).withVReg .mm0 (vecOk_vreg .mm0)).withVReg
        .mm1 (vecOk_vreg .mm1) |>.withVReg .mm2 (vecOk_vreg .mm2)).withVReg .mm3 (vecOk_vreg .mm3)
    · show rspOf c.m0 = c.F + BitVec.ofInt 64 160
      unfold SCtx.F
      rw [show BitVec.ofInt 64 160 = 160#64 from rfl, BitVec.sub_add_cancel]
    · exact (ofInt0 c.sa).symm
    · exact (ofInt0 c.vp).symm
  refine walk_exp hE hp ent_walk hwf hin ⟨rfl, trivial⟩ rfl hm0 ⟨fun S1 hS1 st1 hm1 _ hpc1 ↦ ?_, trivial⟩
  have O := OkAt.of hm1 hS1
  have I1 := I0.leafF P hwf h0 rfl O rfl I0.df
  have hrsp1 : rspOf st1.data = c.F := by rw [O.rsp, hb0]; exact ofInt0 _
  have hrdi : (reg st1.data .rdi).toNat = 4 := by rw [O.rv (.rdi, .lit 4) (by simp)]; rfl
  refine malloc_step hE hS (hpc1.1.trans (got_pc (r := 3) (senv_base (r := 0) rfl) hgw)) (I1.rtPre P (.inl hrsp1)) (by rw [hrdi]; decide)
    (.of (by
      have hal : c.R.toNat % 16 = 8 := P.call.align
      have h1 := P.F_toNat
      have h2 := P.T_le
      unfold SCtx.T at h2
      rw [hrsp1, h1]
      omega) I1.df)
    (fun q hq ↦ P.acc.seg.stk q ((P.sub (.inl hrsp1)).1 q hq)) fun st2 σ' hpc2' hrsp2 hdf2 ⟨hpost, hres, hhole⟩ ↦ ?_
  have hpc2 : st2.pc = Host.addrOf (k + 13) := hpc2'.trans hpc1.2
  rw [hrdi] at hres
  have hsv := hpost.1.1
  have hrsp2' : rspOf st2.data = c.F + 8#64 := by rw [hrsp2, hrsp1]
  have h142 : reg st2.data .r14 = c.sa := (hsv .r14 rfl).trans ((O.r14 rfl).trans senv_base1)
  have hfail : ∀ (env' : Env) (st' : MachineState) {i : Nat},
      Stop.Ok env' k st' (.call allocErrLabel i) → AtAllocFailure st' ∧ AbortStop st' :=
    fun env' st' _ h ↦ ⟨⟨_, by simp [allocFailureEntries, allocErrLabel], h.1⟩, .inl ⟨_, by simp [abortEntries, allocErrLabel], h.1⟩⟩
  rcases hres with ⟨hp0, hl⟩ | ⟨hp0, hh, -, hl⟩
  · -- No memory: `handle_alloc_error`.
    have I2 : SInv c { (⟨c.σ, c.h, c.s, c.tb⟩ : St) with σ := σ' } [] st2.data :=
      (I1.rt P (.inl hrsp1) (os := []) (ns := []) (rest := []) (slot := fun _ ↦ False)
        (List.Perm.refl _) (rtPost_gift hpost (fun q ↦ by simp [not_inRegions_nil]) fun q ↦ by simp [not_inRegions_nil])
        (fun _ h ↦ h.elim) (fun b ↦ by rw [hl.1]; simp) (fun _ hb ↦ absurd hb List.not_mem_nil)
        List.Pairwise.nil hhole hdf2).1
    let env2 := senv c.F c.sa c.vp st2.data [] [] (Host.addrOf (k + 278)).toBitVec
    have hm2 : Match env2 nullS st2.data :=
      match_body trivial hrsp2' h142 ⟨hp0, trivial⟩ trivial trivial
    exact walk_exp hE hp null_walk (I2.wf0 P) (P.env_in .nil) ⟨rfl, trivial⟩ hpc2 hm2
      ⟨fun S2 hS2 st3 _ _ hpc3 ↦ have h := hfail _ _ hpc3; .done _ (.inr ⟨h.1, h.2, hl.2⟩), trivial⟩
  -- The stack's block.
  set p := reg st2.data .rax with hpdef
  let x2 : St := ⟨σ', c.h, c.s, c.tb⟩
  let th : VecHdr := ⟨1#64, p⟩
  have hblk : th.block 4 = [(p, 4)] := VecHdr.block_of_ne (show (1#64 : BitVec 64) ≠ 0 by decide)
  obtain ⟨I2, hag2⟩ := I1.rt P (.inl hrsp1) (os := []) (ns := [(p, 4)]) (rest := [])
    (slot := fun _ ↦ False) (List.Perm.refl _) (rtPost_gift hpost (fun q ↦ by simp [not_inRegions_nil]) fun q ↦ by simp [not_inRegions_nil])
    (fun _ h ↦ h.elim) (fun b ↦ by rw [hl]; simp) (fun b hb ↦ by
      rw [List.mem_singleton.1 hb]
      exact ⟨Nat.succ_pos _, .inr (Handed.mono_gift hh fun _ h ↦ h.elim)⟩)
    (List.pairwise_singleton _ _) hhole hdf2
  rw [List.append_nil] at I2
  have hmem : (p, 4) ∈ [(p, 4)] := List.mem_singleton_self _
  let env3 := senv c.F c.sa c.vp st2.data [(p, 4)] [] (Host.addrOf (k + 278)).toBitVec
  have hwf3 : env3.WFRo := I2.wf1 P (I2.offTmp P hmem) fun _ ↦
    I2.v_blk P (List.mem_append_right _ hmem)
  have hin3 : OIn c.E env3 := P.env_in (.own fun i hi ↦ I2.tmpE P ⟨_, hmem, Hints.inRange_off0 hi⟩)
  have h03 : env3.regions[0]? = some (c.F, frameBytes) := rfl
  have hb3 : env3.base 3 = p := senv_base (r := 0) rfl
  have hrbx : reg st2.data .rbx = c.vp :=
    (hsv .rbx rfl).trans ((O.rv (.rbx, .ptr 2 0) (by simp)).trans (by
      show env.base 2 + BitVec.ofInt 64 0 = _
      rw [ofInt0]; exact senv_base2))
  have hrbp : reg st2.data .rbp = UnOp.apply .trunc .W32 (reg c.m0 .rsi) :=
    (hsv .rbp rfl).trans (O.rv (.rbp, t32 .rsi) (by simp))
  have hm3 : Match env3 allocS st2.data := match_body ⟨rfl, trivial⟩ hrsp2' h142
    ⟨by
      show p = env3.base 3 + BitVec.ofInt 64 0
      rw [ofInt0, hb3], by
      show reg st2.data .rbx = env3.base 2 + BitVec.ofInt 64 0
      rw [ofInt0, hrbx]; exact senv_base2.symm, trivial⟩ trivial trivial
  have hp3 : (Sym.ptr 3 0).eval env3 = p := by
    show env3.base 3 + BitVec.ofInt 64 0 = p
    rw [ofInt0, hb3]
  refine walk_exp hE hp alloc_walk hwf3 hin3 ⟨rfl, trivial, trivial⟩ hpc2 hm3
    ⟨fun S3 hS3 st3 _ hc3 _ ↦ absurd (hp3.symm.trans (by
        have h := hc3.1
        simp only [zTest, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, Sym.low, Width.bits,
          BitVec.setWidth_eq, BitVec.and_self, beq_iff_eq] at h
        exact h)) hp0, fun S3 hS3 st3 hm3' _ hpc3 ↦ ?_,
      trivial⟩
  have O3 := OkAt.of hm3' hS3
  have I3 : SInv c x2 (th.block 4) st3.data := by
    rw [hblk]
    exact I2.leafT P hwf3 h03 rfl (b := p) (n := 4) rfl (fun q hq ↦ inRegions_one.2 hq) O3
      (by simp [allocW]) hdf2
  -- The frame.
  have hv2 : WordE st2.data.dmem c.vp c.v := I2.v_word P
  have ld : ∀ o n, WordAt st2.data.dmem (c.vp + BitVec.ofNat 64 o) 8 n →
      (Sym.load 2 o 8).eval env3 = BitVec.ofNat 64 n := fun o n hw ↦
    ProverAsm.Runtime.X64.Reserve.load_wordAt (by rw [senv_base2]; exact hw)
  have push : ∀ o r, puts entW 0 o (.reg r) = true → o + 8 ≤ frameBytes → clear allocW o = true →
      fw c st3.data.dmem o (reg c.m0 r).toNat := fun o r h1 h2 h3 ↦ by
    refine fw_keep O3 h03 h2 h3 (fw_agree (fun i _ hi ↦ hag2 _ (.inl ?_)) (fw_put O h0 h2 h1))
    have := P.frame_above hrsp1 (o := i) (by omega)
    exact ⟨this.1, this.2, id⟩
  have put : ∀ o v n, puts allocW 0 o v = true → o + 8 ≤ frameBytes → v.eval env3 = BitVec.ofNat 64 n →
      n < 2 ^ 64 → fw c st3.data.dmem o n := fun o v n h1 h2 h3 h4 ↦ by
    have := fw_put O3 h03 h2 h1
    rwa [h3, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h4] at this
  have hfix : Fix c st3.data.dmem := by
    intro q hq
    simp only [SCtx.fix, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine put 24 (.ptr 2 0) _ rfl (by decide) ?_ c.vp.isLt
      show env3.base 2 + BitVec.ofInt 64 0 = _
      rw [ofInt0, ofNat_toNat]; exact senv_base2
    · exact put 88 (.load 2 16 8) _ rfl (by decide) (ld 16 _ hv2.2.2) c.v.c2.lane.toNat_lt
    · exact put 96 (.load 2 8 8) _ rfl (by decide) (ld 8 _ hv2.2.1) c.v.c1.lane.toNat_lt
    · exact put 104 (.load 2 0 8) _ rfl (by decide) (ld 0 _ (by rw [add0]; exact hv2.1))
        c.v.c0.lane.toNat_lt
    · exact push 112 .rbx rfl (by decide) rfl
    · exact push 120 .r12 rfl (by decide) rfl
    · exact push 128 .r13 rfl (by decide) rfl
    · exact push 136 .r14 rfl (by decide) rfl
    · exact push 144 .r15 rfl (by decide) rfl
    · exact push 152 .rbp rfl (by decide) rfl
  have hcv : u32Arg c.m0 .rsi < 2 ^ 32 := BitVec.isLt _
  have hcell : WordAt st3.data.dmem (p + BitVec.ofNat 64 (4 * 0)) 4 (u32Arg c.m0 .rsi) := by
    have e : ((t32 .rbp).eval env3).toNat = u32Arg c.m0 .rsi := by
      show (UnOp.apply .trunc .W32 (reg st2.data .rbp)).toNat = _
      rw [trunc32_toNat, hrbp, trunc32_toNat, Nat.mod_mod]
      exact (BitVec.toNat_setWidth 32 _).symm
    have := word_written4 O3.hm (r := 3) (o := 0) (b := p) (sz := 4) rfl le_rfl (v := t32 .rbp)
      (fun i hi ↦ by rw [O3.mem]; interval_cases i <;> rfl) (by rw [e]; exact hcv)
    rwa [e] at this
  refine .done _ (.inl ⟨hpc3, x2, th, rfl, I3, by rw [O3.rsp, senv_base0]; rfl,
    by rw [O3.r14 rfl]; exact senv_base1, hfix, ⟨put 40 (.lit 1) 1 rfl (by decide) rfl (by decide),
      put 48 (.ptr 3 0) _ rfl (by decide) (by rw [hp3, ofNat_toNat]) p.isLt, le_rfl,
      (by show 4 * (1#64 : BitVec 64).toNat < 2 ^ 63; decide),
      fun i hi ↦ ?_, fun q hq ↦ by rw [List.mem_singleton.1 hq]; exact hcv⟩,
    O3.rv (.rax, .lit 1) (by simp), (O3.rv (.r15, .ptr 3 0) (by simp)).trans hp3⟩)
  obtain rfl : i = 0 := by simpa using hi
  exact hcell

/-! ## The free -/

/-- **The free**: the moved `Vec`'s block freed unless of capacity `0`, back at the head. -/
theorem free_step (P : c.Pre) (hE : c.E.Ok) (hp : Placed code k) (hS : c.E.rt.budget ≤ c.S) {st : MachineState}
    (h : AtElem c k s todo [] st) : Eventually c.E.tr (AtHead c k s todo) st := by
  obtain ⟨hpc, x, th, mh, ps, i, rfl, -, E⟩ := h
  simp only [↓reduceIte] at hpc
  have hgot : "free" ∈ runtimeSyms := by decide
  let env := senv c.F c.sa c.vp st.data [(gotAddr "free", 8)] [3] (Host.addrOf (k + 246)).toBitVec
  have hwf : env.WFRo := E.inv.wf1 P (E.inv.offGot P hgot) (absurd (by simp))
  have hin : OIn c.E env := P.env_in (P.gotE hgot (by decide) (by simp))
  have h0 : env.regions[0]? = some (c.F, frameBytes) := rfl
  have hb0 : env.base 0 = c.F := senv_base0
  have hm : Match env freeS st.data := match_body ⟨rfl, trivial⟩ E.rsp E.r14 trivial trivial
    ⟨senv_base (r := 0) rfl, trivial⟩
  have hcapv : (Sym.load 0 80 8).eval env = mh.cap := (fw_load hb0 E.mcap).trans (ofNat_toNat _)
  refine walk_exp hE hp free_walk hwf hin ⟨trivial, rfl, trivial⟩ hpc hm
    ⟨fun S1 hS1 st1 hm1 hc hpc1 ↦ ?_, fun S1 hS1 st1 hm1 hc hpc1 ↦ ?_, trivial⟩
  · -- No block.
    have O := OkAt.of hm1 hS1
    have hc := hc.1
    dsimp only at hc
    rw [zIs, eval_eq_lit, hcapv] at hc
    have hc : mh.cap = 0 := by simpa using hc
    have hd : st1.data.dmem = st.data.dmem := leaf_same hwf O
    have I1 := E.inv.of_same P hd O.hm.df
    rw [VecHdr.block_of_eq hc, List.append_nil] at I1
    exact .done _ ⟨hpc1, x, th, rfl, I1, by rw [O.rsp, hb0]; rfl, by rw [O.r14 rfl]; exact senv_base1,
      hd ▸ E.fix, hd ▸ E.stack, hd ▸ E.lp⟩
  -- `free` of the moved `Vec`'s block.
  have O := OkAt.of hm1 hS1
  have hc := hc.1
  dsimp only at hc
  rw [zIs, eval_eq_lit, hcapv] at hc
  have hc : mh.cap ≠ 0 := by simpa using hc
  have hblk : mh.block 4 = [(mh.ptr, 4 * mh.cap.toNat)] := VecHdr.block_of_ne hc
  have I1 := E.inv.leafF P hwf h0 rfl O rfl E.inv.df
  have hrsp1 : rspOf st1.data = c.F := by rw [O.rsp, hb0]; exact ofInt0 _
  have hrdi : reg st1.data .rdi = mh.ptr :=
    (O.rv (.rdi, .load 0 32 8) (by simp)).trans ((fw_load hb0 E.mptr).trans (ofNat_toNat _))
  have hpcf : st1.pc = Kraken.label! "free" := hpc1.1.trans
    (got_pc (r := 3) (senv_base (r := 0) rfl) (E.inv.step.frame.2.2.2.2.2.1.1 _ hgot).1)
  refine I1.free_step P hE hS (.inl hrsp1) (o := (mh.ptr, 4 * mh.cap.toNat)) (rest := th.block 4)
    (by rw [hblk]; exact List.perm_append_comm) hpcf hrdi fun st2 σ' hpc2 hrsp2 hsv2 I2 hag ↦ ?_
  have hfr : ∀ i < frameBytes, st2.data.dmem.get? (c.F + BitVec.ofNat 64 i) =
      st1.data.dmem.get? (c.F + BitVec.ofNat 64 i) := fun i hi ↦
    hag _ (.inl (P.frame_above hrsp1 hi))
  have kw : ∀ o n, o + 8 ≤ frameBytes → clear [retW] o = true → fw c st.data.dmem o n →
      fw c st2.data.dmem o n := fun o n h1 h2 h ↦
    fw_agree (fun i _ hi ↦ hfr i (by omega)) (fw_keep O h0 h1 h2 h)
  let env3 := senv c.F c.sa c.vp st2.data [] []
  have hrsp2' : rspOf st2.data = c.F + 8#64 := by rw [hrsp2, hrsp1]
  have h142 : reg st2.data .r14 = c.sa := (hsv2 .r14 rfl).trans ((O.r14 rfl).trans senv_base1)
  have hm3 : Match env3 plainS st2.data := match_body trivial hrsp2' h142 trivial trivial trivial
  refine walk_exp hE hp freed_walk (I2.wf0 P) (P.env_in .nil) ⟨trivial, trivial⟩ (hpc2.trans hpc1.2) hm3
    ⟨fun S3 hS3 st3 hm4 _ hpc3 ↦ ?_, trivial⟩
  have O3 := OkAt.of hm4 hS3
  have hd3 : st3.data.dmem = st2.data.dmem := leaf_same (I2.wf0 P) O3
  refine .done _ ⟨hpc3, { x with σ := σ' }, th, rfl, I2.of_same P hd3 O3.hm.df,
    by rw [O3.rsp, senv_base0]; rfl, by rw [O3.r14 rfl]; exact senv_base1, ?_, ?_, ?_⟩
  · rw [hd3]
    exact (E.fix.keep O h0 rfl).agree fun i hi _ ↦ hfr i hi
  · rw [hd3]
    refine E.stack.keep (fun o n ho h ↦ ?_) fun q hq ↦ (hag q (.inr hq)).trans
      (E.inv.leafF_blk P hwf h0 rfl O rfl (let ⟨b, hb, hqb⟩ := hq; ⟨b, List.mem_append_left _ hb, hqb⟩))
    rcases ho with rfl | rfl
    · exact kw 40 n (by decide) rfl h
    · exact kw 48 n (by decide) rfl h
  · rw [hd3]
    exact ⟨kw 8 _ (by decide) rfl E.lp.1, kw 16 _ (by decide) rfl E.lp.2⟩

/-! ## The end -/

/-- **The end of an empty stack.** -/
theorem done_step (P : c.Pre) (hE : c.E.Ok) (hp : Placed code k) (hS : c.E.rt.budget ≤ c.S) {st : MachineState}
    (h : AtHead c k s [] st) : Eventually c.E.tr (Fin c s) st := by
  obtain ⟨hpc, x, th, rfl, H⟩ := h
  let env := senv c.F c.sa c.vp st.data [] []
  have hwf : env.WFRo := H.inv.wf0 P
  have hin : OIn c.E env := P.env_in .nil
  have hm : Match env plainS st.data := match_body trivial H.rsp H.r14 trivial trivial trivial
  have hl : (Sym.load 0 8 8).eval env = BitVec.ofNat 64 0 := fw_load senv_base0 H.lp.1
  refine walk_exp hE hp head_walk hwf hin (by simp [headE, AllOf, Stop.RetOk]) hpc hm
    ⟨fun S1 hS1 st1 hm1 hc hpc1 ↦ ?_, fun S1 hS1 st1 hm1 hc hpc1 ↦ ?_, trivial⟩
  rotate_left
  · have hc := hc.1
    dsimp only at hc
    rw [eval_zTest hl (by decide)] at hc
    simp at hc
  have O := OkAt.of hm1 hS1
  have hd : st1.data.dmem = st.data.dmem := leaf_same hwf O
  have H1 : Head c x th [] st1.data := H.of_mem P hd (by rw [O.rsp, senv_base0, H.rsp]; rfl)
    (by rw [O.r14 rfl, senv_base1, H.r14]) O.hm.df
  have hgot : "free" ∈ runtimeSyms := by decide
  let env2 := senv c.F c.sa c.vp st1.data [(gotAddr "free", 8)] [3]
  have hwf2 : env2.WFRo := H1.inv.wf1 P (H1.inv.offGot P hgot) (absurd (by simp))
  have hin2 : OIn c.E env2 := P.env_in (P.gotE hgot (by decide) (by simp))
  have hb0 : env2.base 0 = c.F := senv_base0
  have hm2 : Match env2 freeS st1.data := match_body ⟨rfl, trivial⟩ H1.rsp H1.r14 trivial trivial
    ⟨senv_base (r := 0) rfl, trivial⟩
  have hcapv : (Sym.load 0 40 8).eval env2 = th.cap := (fw_load hb0 H1.stack.cap).trans (ofNat_toNat _)
  refine walk_exp hE hp fin_walk hwf2 hin2 ⟨trivial, trivial, trivial⟩ hpc1 hm2
    ⟨fun S2 hS2 st2 hm3 hc hpc2 ↦ ?_, fun S2 hS2 st2 hm3 hc hpc2 ↦ ?_, trivial⟩
  · -- No block: `ret`.
    have O2 := OkAt.of hm3 hS2
    have hc := hc.1
    dsimp only at hc
    rw [zIs, eval_eq_lit, hcapv] at hc
    have hc : th.cap = 0 := by simpa using hc
    have I2 := H1.inv.of_same P (leaf_same hwf2 O2) O2.hm.df
    rw [VecHdr.block_of_eq hc] at I2
    refine .done _ ⟨hpc2.trans (H1.inv.load_ret P hb0 rfl), ?_,
      I2.post (pops O2 hb0 H1.fix fun _ h ↦ h)⟩
    rw [O2.rsp, hb0]
    exact c.F_160 8
  · -- The stack's block: the tail call of `free`.
    have O2 := OkAt.of hm3 hS2
    have hc := hc.1
    dsimp only at hc
    rw [zIs, eval_eq_lit, hcapv] at hc
    have hc : th.cap ≠ 0 := by simpa using hc
    have hd2 : st2.data.dmem = st1.data.dmem := leaf_same hwf2 O2
    have I2 := H1.inv.of_same P hd2 O2.hm.df
    have hblk : th.block 4 = [(th.ptr, 4 * th.cap.toNat)] := VecHdr.block_of_ne hc
    have hrdi : reg st2.data .rdi = th.ptr := (O2.rv (.rdi, .load 0 48 8) (by simp)).trans
      ((fw_load hb0 H1.stack.ptr).trans (ofNat_toNat _))
    have hrsp : rspOf st2.data = c.R := by
      rw [O2.rsp, hb0]
      exact (c.F_160 0).trans (add0 _)
    have hpc' : st2.pc = Kraken.label! "free" := hpc2.trans
      (got_pc (r := 3) (senv_base (r := 0) rfl) (H1.inv.step.frame.2.2.2.2.2.1.1 _ hgot).1)
    refine I2.free_step P hE hS (.inr hrsp) (o := (th.ptr, 4 * th.cap.toNat)) (rest := []) (by rw [hblk]) hpc' hrdi
      fun st3 σ' hpc3 hrsp3 hsv3 I3 _ ↦ ?_
    refine .done _ ⟨hpc3.trans (ProverX64V3Clmul.Runtime.retOf_congr hrsp fun j hj ↦
      I2.ret_same P hj), by rw [hrsp3, hrsp], I3.post fun r hr ↦ (hsv3 r hr).trans
        (pops O2 hb0 H1.fix (fun _ h ↦ List.mem_cons_of_mem _ h) r hr)⟩

end

end ProverX64V3Clmul.Execute.SegWalk.Spread
