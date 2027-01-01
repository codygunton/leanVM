module

public import ProverX64V3Clmul.Execute.Links.SegSlot
public import ProverX64V3Clmul.Execute.Links.SegStep
public import ProverX64V3Clmul.Execute.Links.Walks

/-!
# `Segment::link` (x86-64) meets its contract

Each half `(x, y)` covers and marks `x` (`slot_stage`), hashes it (`hash_stage`) and pushes `y`
onto its links (`push_half`): the machine `SegMem.linkTo x y` (`half_stage`). The entry raises `used`
and pushes the saved registers, the second half's start raises `used` again, the exit pops:
`segment_link_spec`, `LinkSpec` with 64 bytes of stack above the callees', from the contracts of
`Segment::over`, of the links' `reserve_rehash` and of `RawVec<u32>::grow_one`.
-/

namespace ProverX64V3Clmul.Execute.Links

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.RawVec (GrowOneSpecFor)
open ProverAsm.Runtime.HashTable (foldHash32)
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Execute.SegWalk
open ProverX64V3Clmul.Execute.WalkMem (u32GrowOneLabel)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt toNat_sub_of_le)
open ProverX64V3Clmul.Pool.Fixups (load_eval)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (SegMem)

public section

/-! ## The model -/

/-- **`linkTo` in steps**: `used` raised, the cell marked, the links set. -/
theorem linkTo_eq (s : SegMem GPow) (x y : Nat) :
    s.linkTo x y = setLinksS (markS (s.ensure x) x) (fun k ↦ if k = x then
      (markS (s.ensure x) x).seg.links x ++ [y] else (markS (s.ensure x) x).seg.links k) := by
  unfold SegMem.linkTo markS
  dsimp only
  generalize (s.ensure x).slot x = p
  obtain ⟨v, t⟩ := p
  rfl

theorem markS_own (s : SegMem GPow) (x : Nat) : (markS s x).seg.own = s.seg.own := by
  have hs : (s.slot x).2.seg.own = s.seg.own := by
    unfold SegMem.slot; split
    · rfl
    · exact over_own s x
  unfold markS; split
  · exact (setSlot_own _ _ _).trans hs
  · exact hs

section
variable {g : LinkG} {mp : UInt32 → Option (List Nat)}

/-- A key's value is a full bucket's. -/
theorem full_of_key (hr : g.Rep foldHash32 mp) {k : UInt32} {v : List Nat} (h : mp k = some v) :
    ∃ i ≤ g.mask, g.Full i ∧ g.key i = k ∧ g.val i = v := by
  obtain ⟨n, -, j, -, hf, hk, -⟩ := hr.reach k v h
  refine ⟨_, Nat.and_le_right, hf, hk, ?_⟩
  have := hr.full _ Nat.and_le_right hf
  rw [hk, h] at this
  exact (Option.some.inj this).symm

end

variable [Host] {k : Nat} {c : SCtx} {h : Half} {x y : UInt32} {σ1 : RtState} {h1 : SegHdrs}
  {s1 : SegMem GPow} {tb1 : Option GPowHdr}

/-! ## The push on the segment -/

/-- **The push**: from the half's hash to its end, `y` on `x`'s links. -/
theorem hash_stage (hp : Placed SegmentLink.code k)
    (W : HalfWalks SegmentLink.code (jumpTable SegmentLink.code) h)
    (WL : Walks SegmentLink.code (jumpTable SegmentLink.code) segCuts h.L) (P : c.Pre)
    (hreh : LinksRehashKept c.rt c.S) (hgo : GrowOneSpecFor u32GrowOneLabel 4 4 c.rt c.S)
    (st : MachineState) (hA : AtHash c h k x y s1 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ σ2 h2 tb2, SB c σ2 h2 (setLinksS s1 (fun k ↦
        if k = x.toNat then s1.seg.links x.toNat ++ [y.toNat] else s1.seg.links k)) tb2
          st'.data.dmem ∧ Body (c.lctx h.L) x y 0 st'.data ∧
        (h.L.last = false → reg st'.data .r14 = c.sa) ∧ st'.pc = Host.addrOf (k + h.L.fin)) ∨
      AtStop st') st := by
  obtain ⟨σ1, h1, tb1, B, Rg, h14, hcR, hpc⟩ := hA
  obtain ⟨-, hsz, ho, hpl, h9⟩ := Half.wf_facts W.wf
  have O := B.on
  have hRF : rspOf (c.up st.data.dmem) = c.F + 64#64 := c.R_eq
  have hoL : h.L.o + 32 ≤ h.L.sz := by rw [ho, hsz]; decide
  have G : (c.lctx h.L).Geo := SegOn.geo O hRF P.F_lt (by have hal : c.R.toNat % 16 = 8 := P.call.align; have := P.F_toNat; have := P.S_le; omega) hsz hoL hpl
  obtain ⟨g, mp, lvh, H, hg, hmp, hlv⟩ := SegOn.links O hRF hsz ho hpl
  have H' : LH (c.lctx h.L) σ1 st.data.dmem h1.x.linkCtrl g mp lvh := H
  -- The registers of the probe.
  let env := lenv c.F c.sa 272 st.data [] []
  have hwf : env.WFRo := lenv_wf (B.base P) (by simp) (fun i hi ↦ absurd hi (by simp))
  have hm : Match env (bodyS 272 [] []) st.data := match_body (rs := []) (noSelf := false) trivial
    Rg.rsp (fun _ ↦ h14) trivial trivial trivial trivial
  refine walk_exp hp W.hash hwf (by simp [Half.hashE, AllOf, Stop.RetOk]) hpc hm
    ⟨fun S hS st1 hm1 _ hpc1 ↦ ?_, trivial⟩
  have O1 := OkAt.of hm1 hS
  have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq_ro hwf O1.mem
  have hc0 : (Sym.reg h.cR).eval env = BitVec.ofNat 64 x.toNat := hcR
  have hash := eval_hashY (env := env) kY_eval hc0
  have T : TabRegs (c.lctx h.L) h1.x.linkCtrl g x st1.data := by
    refine ⟨(O1.r14 rfl).trans lenv_base1, ?_, ?_, ?_, ?_⟩
    · rw [O1.rv (.rax, .load 1 h.L.o 8) (by simp)]
      refine (load_eval (v := h1.x.linkCtrl.toNat) ?_).trans (toNat_ofNat_toNat _)
      rw [lenv_base1]; exact H'.tab.tab.ptr
    · rw [O1.rv (.rcx, .load 1 (h.L.o + 8) 8) (by simp)]
      refine load_eval ?_
      rw [lenv_base1, BitVec.ofNat_add, ← BitVec.add_assoc]
      exact H'.tab.tab.mask
    · exact (O1.rv (h.L.hR, hashY kY (.reg h.cR)) (by simp)).trans hash
    · rw [O1.rv (h.L.tR, h2Y kY (.reg h.cR)) (by simp)]
      show ((h2Y kY (.reg h.cR)).eval env).toNat % 256 = _
      rw [eval_h2Y kY_eval hc0]
      exact Nat.mod_eq_of_lt (HashTable.h2 (foldHash32 x)).toNat_lt
  refine (push_half (fun _ h ↦ ProverX64V3Clmul.Shim.atStop_of_atAllocFailure h.1) hp WL G hreh (fun σ h _ ↦ hgo σ h)
    st1 (hd ▸ H') (Rg.of_leaf h9 O1 (by simp) (by simp)) T hpc1
    ((O1.rv (.rsi, hashY kY (.reg h.cR)) (by simp)).trans hash)
    (O1.rv (.rdx, .lit 0) (by simp))
    (h2At_of_h2YL kY_eval hc0 (O1.vr (.mm0, _) List.mem_cons_self))
    (h2At_ones (O1.vr (.mm1, _) (List.mem_cons_of_mem _ List.mem_cons_self)))).mono fun st2 h2 ↦ ?_
  rcases h2 with ⟨σ2, ctrl2, g2, lvh2, hs, H2, Rg2, h142, hpc2⟩ | h2
  swap
  · exact .inr h2
  refine .inl ⟨σ2, setLinksH h1 ctrl2 (segT g2) (gBlocks g2 lvh2), tb1, ?_, Rg2, h142, hpc2⟩
  -- No entry is empty, the table is allocated.
  have hne0 : ∀ i ≤ g.mask, g.Full i → g.val i ≠ [] := by
    have := O.held.full.seg.links.nonempty
    rw [← hg] at this
    exact this
  have hne : ∀ i ≤ g2.mask, g2.Full i → g2.val i ≠ [] := fun i hi hf ↦ by
    have h' := H2.tab.rep.full i hi hf
    split at h'
    · rw [← Option.some.inj h']; simp
    · obtain ⟨j, hj, hfj, -, hvj⟩ := full_of_key H'.tab.rep h'
      rw [← hvj]; exact hne0 j hj hfj
  have hm2 : g2.mask ≠ 0 := by
    obtain ⟨i, hi, hf, -⟩ := full_of_key H2.tab.rep (k := x)
      (v := linksOf mp x.toNat ++ [y.toNat]) (by simp)
    exact H2.mask_ne hi hf
  have hs' : LStep (c.lctx h.L) σ1 (lb h1.x.linkCtrl g lvh) σ2 (lb ctrl2 g2 lvh2)
      (c.up st.data.dmem) (c.up st2.data.dmem) := by
    rw [← hd]; exact ⟨hs.frame, hs.live, hs.src, hs.hole⟩
  have hstep := SegOn.link_step O hRF ho H hg hlv hs' H2 hne hm2
  rw [linksOf_set, hmp] at hstep
  exact B.next P hstep (fun _ hp' ↦ hp') rfl

/-- **A half**: from the ownership test, `used` raised, to the half's end at `linkTo x y`. -/
theorem half_stage (hp : Placed SegmentLink.code k)
    (W : HalfWalks SegmentLink.code (jumpTable SegmentLink.code) h)
    (WL : Walks SegmentLink.code (jumpTable SegmentLink.code) segCuts h.L) (P : c.Pre)
    (hO : OverSpec c.rt c.S) (hreh : LinksRehashKept c.rt c.S)
    (hgo : GrowOneSpecFor u32GrowOneLabel 4 4 c.rt c.S) (st : MachineState)
    (B : SB c σ1 h1 (s1.ensure x.toNat) tb1 st.data.dmem) (Rg : Body (c.lctx h.L) x y 0 st.data)
    (h14 : reg st.data .r14 = c.sa) (hcR : reg st.data h.cR = BitVec.ofNat 64 x.toNat)
    (haR : (reg st.data h.aR).toNat % 2 ^ 32 = x.toNat)
    (hrdi : h.ent = true → reg st.data .rdi = c.sa) (hpc : st.pc = Host.addrOf (k + h.cov)) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ σ2 h2 tb2, SB c σ2 h2 (s1.linkTo x.toNat y.toNat) tb2
          st'.data.dmem ∧ Body (c.lctx h.L) x y 0 st'.data ∧
        (h.L.last = false → reg st'.data .r14 = c.sa) ∧ st'.pc = Host.addrOf (k + h.L.fin)) ∨
      AtStop st') st := by
  refine (slot_stage hp W P hO st B Rg h14 hcR haR hrdi hpc).bind fun st1 h1 ↦ ?_
  rcases h1 with h1 | h1
  · rw [linkTo_eq]
    exact hash_stage hp W WL P hreh hgo st1 h1
  · exact .done _ (.inr h1)

/-! ## The entry -/

omit [Host] in
/-- **`used` raised in the body.** -/
theorem SB.ensure [Kraken.Labels] {d : DataMem} (P : c.Pre) (B : SB c σ1 h1 s1 tb1 d)
    {d2 : DataMem} {x : Nat}
    (hk : Kept d d2) (hw : SameOutside d d2 (InRange (c.sa + 248#64) 8))
    (hu : WordAt d2 (c.sa + 248#64) 8 (max s1.seg.used (x + 1))) :
    SB c σ1 h1 (s1.ensure x) tb1 d2 := by
  have H := B.on.held
  have hnw : NoWrap c.sa segBytes := H.disj.1 _ List.mem_cons_self
  exact B.write P hk hw (fun p hp ↦ .inl (.inl (inRange_part hnw (o := 248) (by decide) hp))) rfl
    (fun _ he ↦ he) (H.ensure hk (fun p _ hp ↦ hw p hp) hu) rfl rfl

/-- **The entry**: `used` raised for `a`, the saved registers pushed, the arguments moved. -/
theorem entry_stage (hp : Placed SegmentLink.code k) (P : c.Pre)
    (hx : x.toNat = u32Arg c.m0 .rsi) (hy : y.toNat = u32Arg c.m0 .rdx) :
    Eventually (step1 Host.exe) (fun st' ↦ SB c c.σ c.h (c.s.ensure x.toNat) c.tb st'.data.dmem ∧
      Body (c.lctx segA) x y 0 st'.data ∧ reg st'.data .r14 = c.sa ∧
      reg st'.data .r15 = BitVec.ofNat 64 x.toNat ∧ (reg st'.data .rsi).toNat % 2 ^ 32 = x.toNat ∧
      reg st'.data .rdi = c.sa ∧ st'.pc = Host.addrOf (k + 17)) ⟨c.m0, Host.addrOf (k + 0)⟩ := by
  have hT := P.S_le
  have htop := P.top
  have hF := P.F_toNat
  have O := P.on
  have H := O.held
  have hself : (c.sa, segBytes) ∈ segRegions c.sa c.ga c.pgt c.n c.pg c.h c.gh c.s.mem.g :=
    List.mem_cons_self
  have hnw : NoWrap c.sa segBytes := H.disj.1 _ hself
  have hstk : ∀ {p}, scratchRet c.m0 (c.S + 64) p → (c.m0.dmem.get? p).isSome := fun hp' ↦
    mapped_byte O.rt.1.2.2 hp'
  have hbase : Base c.F c.sa 272 c.m0.dmem := by
    refine ⟨fun i hi ↦ hstk (P.frame_stack hi), by unfold NoWrap frameBytes; omega,
      H.mapped _ List.mem_cons_self, hnw, ?_⟩
    have := O.stack _ hself
    unfold Apart at this ⊢
    unfold frameBytes
    rw [toNat_sub_of_le hT] at this
    dsimp only [segBytes] at this
    omega
  let env := lenv c.F c.sa 272 c.m0 [] []
  have hwf : env.WFRo := lenv_wf hbase (by simp) (fun i hi ↦ absurd hi (by simp))
  have hm : Match env (entS 272) c.m0 :=
    (((match_ofMachine_ro (m := c.m0) (regions := [(c.F, frameBytes), (c.sa, 272)])
      (vars := fun _ ↦ 0) (ret := 0) (ro := []) (sregions := [frameBytes, 272])
      (known := [(.rsp, .ptr 0 64), (.rdi, .ptr 1 0)]) (labels := []) (bounds := []) (aliases := [])
      (by simp [RegionsOk]) ⟨c.R_eq, by
        show reg c.m0 .rdi = env.base 1 + BitVec.ofInt 64 0
        rw [lenv_base1, ofInt0], trivial⟩ trivial trivial
      trivial).withVReg .mm0 (vecOk_vreg .mm0)).withVReg .mm1 (vecOk_vreg .mm1)
        |>.withVReg .mm2 (vecOk_vreg .mm2)).withVReg .mm3 (vecOk_vreg .mm3)
  refine walk_exp (st := ⟨c.m0, Host.addrOf (k + 0)⟩) hp ent_walk hwf
    (by simp [entE, AllOf, Stop.RetOk]) rfl hm ⟨fun S hS st1 hm1 _ hpc1 ↦ ?_, trivial⟩
  have O1 := OkAt.of hm1 hS
  have hk1 : Kept c.m0.dmem st1.data.dmem := hm1.kept_ro hwf
  have hr0 : env.regions[0]? = some (c.F, frameBytes) := rfl
  have hr1 : env.regions[1]? = some (c.sa, 272) := rfl
  -- What the leaf writes: `used` and the seven slots.
  let X : BitVec 64 → Prop := fun p ↦ InRange (c.sa + 248#64) 8 p ∨
    (c.F.toNat + 8 ≤ p.toNat ∧ p.toNat < c.F.toNat + 64)
  have hw1 : SameOutside c.m0.dmem st1.data.dmem X := fun p hp' ↦
    hm1.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1', h2'⟩ ↦ hp' (by
      rw [O1.mem] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hr1, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, -⟩ := hb
        exact .inl (inRange_add (o := 248) h1' h2')
      all_goals
        rw [hr0, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, -⟩ := hb
        dsimp only at h1' h2'
        exact .inr (by omega))
  have hstkX : ∀ p, c.F.toNat + 8 ≤ p.toNat ∧ p.toNat < c.F.toNat + 64 →
      scratchRet c.m0 (c.S + 64) p ∧ scratch c.m0 (c.S + 64) p := fun p hp' ↦ by
    rw [P.stack_iff, ProverX64V3Clmul.KeccakGkr.scratch_iff hT]
    show _ ∧ c.R.toNat - _ ≤ _ ∧ _ < c.R.toNat
    omega
  have h248 : ∀ p, InRange (c.sa + 248#64) 8 p → InRange c.sa segBytes p := fun p hp' ↦
    inRange_part hnw (o := 248) (by decide) hp'
  have hXs : ∀ p, X p → SegW c.sa c.h c.s.seg c.pg c.n p ∨ scratch c.m0 (c.S + 64) p := fun p hp' ↦
    hp'.elim (fun h' ↦ .inl (.inl (h248 p h'))) fun h' ↦ .inr (hstkX p h').2
  -- `used`.
  have hsc := Scalars.of_full H.full
  have hult : c.s.seg.used < 2 ^ 64 := lt_of_lt_of_eq (LoopEnv.lt_of_wordAt hsc.used) (by norm_num)
  have hrsi : (env.regs .rsi).toNat % 2 ^ 32 = x.toNat := by
    rw [hx]; exact ProverX64V3Clmul.Execute.SegWalk.HeapBase.low32_reg _
  have hrdx : (env.regs .rdx).toNat % 2 ^ 32 = y.toNat := by
    rw [hy]; exact ProverX64V3Clmul.Execute.SegWalk.HeapBase.low32_reg _
  have hxl := x.toNat_lt
  have hu : WordAt st1.data.dmem (c.sa + 248#64) 8 (max c.s.seg.used (x.toNat + 1)) :=
    word_of_write hm1 hr1 (o := 248) (n := 8) (by decide) (v := maxS (t32 .rsi))
      (fun j hj ↦ by rw [O1.mem]; exact findWrite_head hj)
      (eval_maxS (eval_t32 hrsi) (LoopEnv.load_of_wordAt lenv_base1 hsc.used) hult)
      (by show _ < 2 ^ 64; omega)
  have hH1 : SegHeld c.σ st1.data.dmem c.sa c.h (c.s.ensure x.toNat) c.pg c.pgt c.ga c.n c.gh
      c.tb := H.ensure hk1 (fun p hf hn ↦ hw1 p fun h' ↦ h'.elim hn fun h' ↦
        O.stack_foot (hstkX p h').1 hf) hu
  have hown : ∀ p, X p → ¬ c.σ.own p := fun p hp' ↦ hp'.elim
    (fun h' ↦ H.notOwned p ⟨_, hself, h248 p h'⟩) fun h' ↦ O.rt.2.2.2.1 p (hstkX p h').1
  have hstep : c.Run (scratch c.m0 (c.S + 64)) c.σ c.h c.s c.tb c.σ c.h (c.s.ensure x.toNat) c.tb
      c.m0 (c.up st1.data.dmem) :=
    SegStep.of_writes (m := c.m0) (m' := c.up st1.data.dmem) O.rt.2.1 O.rt.2.2.1 O.rt.2.2.2.2.1
      H.live hk1 hw1 hXs hown
      (fun l hl i hi hp' ↦ hp'.elim (fun h' ↦ H.got _ hself l hl i hi (h248 _ h'))
        fun h' ↦ O.rt.2.2.2.2.2 l hl i hi (hstkX _ h').1) hH1 rfl
      fun p hp' ↦ hp'.elim (fun h' ↦ mapped_byte (H.mapped _ List.mem_cons_self) (h248 p h'))
        fun h' ↦ hstk (hstkX p h').1
  have hrsp1 : rspOf st1.data = c.F + 8#64 := by rw [O1.rsp, lenv_base0]; rfl
  have hrbx : reg st1.data .rbx = BitVec.ofNat 64 x.toNat :=
    (O1.rv (.rbx, t32 .rsi) (by simp)).trans (eval_t32 hrsi)
  have hrbp : reg st1.data .rbp = BitVec.ofNat 64 y.toNat :=
    (O1.rv (.rbp, t32 .rdx) (by simp)).trans (eval_t32 hrdx)
  refine .done _ ⟨⟨hstep, O.of_step hstep rfl P.call.df fun p hp' ↦ P.stack_ro ?_, fun y' hy' ↦ ?_,
    fun i hi ↦ ?_, rfl⟩, ⟨hrsp1, ?_, ?_, fun h' ↦ (Bool.false_ne_true h').elim, hm1.df.trans P.call.df⟩,
    (O1.r14 rfl).trans lenv_base1, (O1.rv (.r15, t32 .rsi) (by simp)).trans (eval_t32 hrsi), ?_, ?_,
    hpc1⟩
  · rw [ProverX64V3Clmul.KeccakGkr.scratch_iff hT] at hp'
    rw [P.stack_iff]
    change c.R.toNat - _ ≤ _ ∧ _ < c.R.toNat at hp'
    omega
  · -- A saved register's slot.
    have sl : ∀ (o : Nat) (r : Reg64), o + 8 ≤ frameBytes →
        (∀ j < 8, findWrite 0 (o + j) S.mem = some (.reg r, j)) →
        WordAt st1.data.dmem (c.F + BitVec.ofNat 64 o) 8 (reg c.m0 r).toNat := fun o r h1' h2' ↦
      word_of_write hm1 hr0 h1' h2' rfl (reg c.m0 r).isLt
    simp only [SCtx.saved, List.mem_cons, List.not_mem_nil, or_false] at hy'
    rw [O1.mem] at sl
    rcases hy' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact sl _ _ (by decide) (by intro j hj; interval_cases j <;> rfl)
  · -- The return address.
    refine hw1 _ fun h' ↦ ?_
    have e : (c.R + BitVec.ofNat 64 i).toNat = c.R.toNat + i := toNat_add_of_lt (by omega)
    rcases h' with h' | h'
    · refine O.stack_foot (p := c.R + BitVec.ofNat 64 i) (by rw [P.stack_iff, e]; omega)
        (.inl ⟨_, hself, h248 _ h'⟩)
    · rw [e] at h'; omega
  · show (reg st1.data .rbx).toNat % 2 ^ 32 = _
    rw [hrbx]; exact ofNat_low32 x
  · show (reg st1.data .rbp).toNat % 2 ^ 32 = _
    rw [hrbp]; exact ofNat_low32 y
  · rw [O1.ks .rsi (by simp)]; exact hrsi
  · rw [O1.rv (.rdi, .ptr 1 0) (by simp)]
    show env.base 1 + BitVec.ofInt 64 0 = _
    rw [lenv_base1, ofInt0]

/-- **The second half's start**: `used` raised for `b`. -/
theorem used_stage (hp : Placed SegmentLink.code k) (P : c.Pre) (st : MachineState)
    (B : SB c σ1 h1 s1 tb1 st.data.dmem) (Rg : Body (c.lctx segA) x y 0 st.data)
    (h14 : reg st.data .r14 = c.sa) (hpc : st.pc = Host.addrOf (k + 132)) :
    Eventually (step1 Host.exe) (fun st' ↦ SB c σ1 h1 (s1.ensure y.toNat) tb1 st'.data.dmem ∧
      Body (c.lctx segB) y x 0 st'.data ∧ reg st'.data .r14 = c.sa ∧
      reg st'.data .rdx = BitVec.ofNat 64 y.toNat ∧ st'.pc = Host.addrOf (k + 138)) st := by
  have H := B.on.held
  let env := lenv c.F c.sa 272 st.data [] []
  have hwf : env.WFRo := lenv_wf (B.base P) (by simp) (fun i hi ↦ absurd hi (by simp))
  have hm : Match env (bodyS 272 [] []) st.data := match_body (rs := []) (noSelf := false) trivial
    Rg.rsp (fun _ ↦ h14) trivial trivial trivial trivial
  refine walk_exp hp used_walk hwf (by simp [usedE, AllOf, Stop.RetOk]) hpc hm
    ⟨fun S hS st1 hm1 _ hpc1 ↦ ?_, trivial⟩
  have O := OkAt.of hm1 hS
  have hr1 : env.regions[1]? = some (c.sa, 272) := rfl
  have hsc := Scalars.of_full H.full
  have hult : s1.seg.used < 2 ^ 64 := lt_of_lt_of_eq (LoopEnv.lt_of_wordAt hsc.used) (by norm_num)
  have hyl := y.toNat_lt
  have hyR : (env.regs .rbp).toNat % 2 ^ 32 = y.toNat := Rg.yR
  refine .done _ ⟨B.ensure P (hm1.kept_ro hwf) (fun p hp' ↦
      hm1.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1', h2'⟩ ↦ hp' ?_)
    (word_of_write hm1 hr1 (o := 248) (n := 8) (by decide) (v := maxS (t32 .rbp))
      (fun j hj ↦ by rw [O.mem]; exact findWrite_head hj)
      (eval_maxS (eval_t32 hyR) (LoopEnv.load_of_wordAt lenv_base1 hsc.used) hult)
      (by show _ < 2 ^ 64; omega)),
    ⟨by rw [O.rsp, lenv_base0]; rfl, ?_, ?_, fun h' ↦ (Bool.false_ne_true h').elim, hm1.df.trans Rg.df⟩,
    (O.r14 rfl).trans lenv_base1, (O.rv (.rdx, t32 .rbp) (by simp)).trans (eval_t32 hyR), hpc1⟩
  · rw [O.mem, List.mem_singleton] at hw
    subst hw
    rw [hr1, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, -⟩ := hb
    exact inRange_add (o := 248) h1' h2'
  · show (reg st1.data .rbp).toNat % 2 ^ 32 = _
    rw [O.ks .rbp (by simp)]; exact Rg.yR
  · show (reg st1.data .rbx).toNat % 2 ^ 32 = _
    rw [O.ks .rbx (by simp)]; exact Rg.kR

/-! ## The exit -/

/-- **The exit**: the saved registers popped, back at the return address, `SegCallPost` of the
body's machine. -/
theorem exit_stage (hp : Placed SegmentLink.code k) (P : c.Pre) (st : MachineState)
    (B : SB c σ1 h1 s1 tb1 st.data.dmem) (hrsp : rspOf st.data = c.F + 8#64)
    (hdf : st.data.df = false) (hpc : st.pc = Host.addrOf (k + 252)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf c.m0 ∧
      rspOf st'.data = rspOf c.m0 + 8#64 ∧ SegCallPost c.rt (c.S + 64) c.σ c.sa c.h c.s c.pg c.pgt
        c.ga c.n c.gh c.tb s1 (fun _ ↦ False) (fun _ _ ↦ True) c.m0 st'.data) st := by
  have hT := P.S_le
  have htop := P.top
  have hF := P.F_toNat
  let env := lenv c.F c.sa 272 st.data [] []
  have hwf : env.WFRo := lenv_wf (B.base P) (by simp) (fun i hi ↦ absurd hi (by simp))
  have hm : Match env (exitS 272) st.data := match_body (rs := []) (noSelf := true) trivial hrsp
    (fun h' ↦ absurd h' (by decide)) trivial trivial trivial trivial
  refine walk_exp hp exit_walk hwf ⟨trivial, trivial⟩ hpc hm ⟨fun S hS st1 hm1 _ hpc1 ↦ ?_, trivial⟩
  have O := OkAt.of hm1 hS
  have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq_ro hwf O.mem
  have pop : ∀ y ∈ SCtx.saved, (y.2, Sym.load 0 y.1 8) ∈ [(Reg64.rbx, Sym.load 0 16 8),
      (.r12, .load 0 24 8), (.r13, .load 0 32 8), (.r14, .load 0 40 8), (.r15, .load 0 48 8),
      (.rbp, .load 0 56 8)] → reg st1.data y.2 = reg c.m0 y.2 := fun y hy hmem ↦ by
    refine (O.rv _ hmem).trans ?_
    refine (load_eval (v := (reg c.m0 y.2).toNat) ?_).trans (toNat_ofNat_toNat _)
    rw [lenv_base0]; exact B.saves y hy
  have hsv : ∀ r, calleeSaved r = true → st1.data.regs.get64 r = c.m0.regs.get64 r := by
    intro r hr
    cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
    · exact pop (16, .rbx) (by simp [SCtx.saved]) (by simp)
    · exact pop (56, .rbp) (by simp [SCtx.saved]) (by simp)
    · exact pop (24, .r12) (by simp [SCtx.saved]) (by simp)
    · exact pop (32, .r13) (by simp [SCtx.saved]) (by simp)
    · exact pop (40, .r14) (by simp [SCtx.saved]) (by simp)
    · exact pop (48, .r15) (by simp [SCtx.saved]) (by simp)
  have hs := B.step.of_same (m2 := st1.data) fun p ↦ by rw [hd]; rfl
  refine .done _ ⟨?_, ?_, hs.post hsv (hm1.df.trans hdf) (fun _ h' ↦ .inl h') trivial⟩
  · -- The return address is the entry's.
    rw [show st1.pc = Int64.ofBitVec ((Sym.load 0 64 8).eval env) from hpc1]
    have hget : ∀ j < 8, c.m0.dmem.get? (rspOf c.m0 + BitVec.ofNat 64 j) =
        some ((c.m0.dmem.get? (rspOf c.m0 + BitVec.ofNat 64 j)).getD 0) := fun j hj ↦ by
      have : (c.m0.dmem.get? (rspOf c.m0 + BitVec.ofNat 64 j)).isSome := by
        refine mapped_byte P.on.rt.1.2.2 (P.stack_iff.2 ?_)
        rw [show (rspOf c.m0 + BitVec.ofNat 64 j).toNat = c.R.toNat + j from
          toNat_add_of_lt (by change c.R.toNat + j < _; omega)]
        omega
      revert this
      cases c.m0.dmem.get? (rspOf c.m0 + BitVec.ofNat 64 j) <;> simp
    rw [retOf, loadInt_of_get? _ _ 8 _ hget, Option.getD_some]
    show Int64.ofBitVec (env.load 0 64 8) = _
    unfold Env.load
    congr 3
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    have e : env.base 0 + BitVec.ofNat 64 (64 + j) = c.R + BitVec.ofNat 64 j := by
      rw [lenv_base0, BitVec.ofNat_add, ← BitVec.add_assoc, ← c.R_eq]
    show (st.data.dmem.get? _).getD 0 = _
    rw [e, B.retA j hj]
  · rw [O.rsp, lenv_base0]
    show _ = c.R + 8#64
    rw [c.R_eq, show BitVec.ofInt 64 72 = 64#64 + 8#64 from by decide, BitVec.add_assoc]

end

public section

/-- **`Segment::link` meets `LinkSpec`** with 64 bytes of stack above its callees' `S`. -/
theorem segment_link_spec [Host] {k : Nat} (hp : Placed SegmentLink.code k) {rt : Runtime} {S : Nat}
    (hO : OverSpec rt S) (hreh : LinksRehashKept rt S)
    (hgo : GrowOneSpecFor u32GrowOneLabel 4 4 rt S) : LinkSpec rt (S + 64) := by
  intro σ h s pg pgt ga n gh tb m0 hpre
  let c : SCtx := ⟨rt, S, σ, h, s, pg, pgt, ga, n, gh, tb, m0⟩
  have P : c.Pre := hpre
  let x : UInt32 := UInt32.ofBitVec ((reg m0 .rsi).setWidth 32)
  let y : UInt32 := UInt32.ofBitVec ((reg m0 .rdx).setWidth 32)
  have hx : x.toNat = u32Arg c.m0 .rsi := rfl
  have hy : y.toNat = u32Arg c.m0 .rdx := rfl
  rw [show Kraken.label! linkLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  refine (entry_stage hp P hx hy).bind fun st1 ⟨B1, R1, h14, h15, hsi, hdi, hpc1⟩ ↦ ?_
  refine (half_stage (h := halfA) hp halfA_walks segA_walks P hO hreh hgo st1 B1 R1 h14 h15 hsi
    (fun _ ↦ hdi) hpc1).bind fun st2 h2 ↦ ?_
  rcases h2 with ⟨σ2, h2, tb2, B2, R2, h142, hpc2⟩ | h2
  swap
  · exact .done _ (.inr h2)
  refine (used_stage hp P st2 B2 R2 (h142 rfl) hpc2).bind fun st3 ⟨B3, R3, h143, hdx, hpc3⟩ ↦ ?_
  refine (half_stage (h := halfB) hp halfB_walks segB_walks P hO hreh hgo st3 B3 R3 h143 hdx R3.kR
    (fun h' ↦ absurd h' (by decide)) hpc3).bind fun st4 h4 ↦ ?_
  rcases h4 with ⟨σ4, h4, tb4, B4, R4, -, hpc4⟩ | h4
  swap
  · exact .done _ (.inr h4)
  refine (exit_stage hp P st4 B4 R4.rsp R4.df hpc4).mono fun st5 ⟨e1, e2, e3⟩ ↦ .inl ⟨e1, e2, ?_⟩
  show SegCallPost rt (S + 64) σ (reg m0 .rdi) h s pg pgt ga n gh tb
    (s.link (u32Arg m0 .rsi) (u32Arg m0 .rdx)) (fun _ ↦ False) (fun _ _ ↦ True) m0 st5.data
  rw [show u32Arg m0 .rsi = x.toNat from rfl, show u32Arg m0 .rdx = y.toNat from rfl]
  exact e3

#guard_axioms segment_link_spec

end

end ProverX64V3Clmul.Execute.Links
