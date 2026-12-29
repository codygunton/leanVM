module

public import ProverX64V3Clmul.Execute.Links.MemSlot
public import ProverX64V3Clmul.Runtime.GrowOneAbort
public import ProverX64V3Clmul.Execute.Links.SegLink
public import ProverX64V3Clmul.Execute.WalkMem.LinksLt

/-!
# `Mem::link` (x86-64) meets its contract

Each half `(x, y)` covers and marks `x` (`cov_stage`, `cell_stage`), hashes it and pushes `y` onto
its links (`push_stageM`): the `Mem` `linkTo x y` (`half_stageM`). The entry pushes the saved
registers, `mov_stage` moves `y` for the second half, the exit pops: `mem_link_spec`, `MemLinkSpec`
with 64 bytes of stack above the callees', from the contracts of `Mem::grow`, of the links'
`reserve_rehash` and of `RawVec<u32>::grow_one`.
-/

namespace ProverX64V3Clmul.Execute.Links

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Runtime (AllocAbort GrowOneAbortFor GrowFits)
open ProverAsm.Runtime.HashTable (foldHash32)
open ProverX64V3Clmul.Execute.WalkMem ProverX64V3Clmul.Execute.WalkMem.Swap
open ProverX64V3Clmul.Execute.SegWalk (u32Arg)
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt scratch_iff)
open ProverX64V3Clmul.Pool.Fixups (load_eval foldC)
open ProverAsm.Model.Execute (Mem Cell)
open ProverAsm.Model.Hints (GPow)

public section

/-! ## The model -/

/-- **`linkTo` in steps**: the cell covered, marked, the links set. -/
theorem linkTo_eqM (m : Mem GPow) (x y : Nat) :
    m.linkTo x y = { markM (m.ensure x) x with
      links := fun k ↦ if k = x then (markM (m.ensure x) x).links x ++ [y]
        else (markM (m.ensure x) x).links k } := rfl

theorem markM_links (m : Mem GPow) (x : Nat) : (markM m x).links = m.links := by
  unfold markM; split <;> rfl

theorem markM_used (m : Mem GPow) (x : Nat) : (markM m x).used = m.used := by
  unfold markM; split <;> rfl

theorem ensure_linksM (m : Mem GPow) (x : Nat) : (m.ensure x).links = m.links := by
  unfold Mem.ensure; split <;> rfl

/-- A covered cell is below `used`. -/
theorem used_ensure (m : Mem GPow) (x : Nat) : x < (m.ensure x).used := by
  unfold Mem.ensure
  split
  · exact Nat.lt_succ_self x
  · omega

/-- `linkTo` appends one link at most. -/
theorem linkTo_len (m : Mem GPow) (x y c : Nat) : ((m.linkTo x y).links c).length ≤ (m.links c).length + 1 := by
  rw [linkTo_eqM]
  dsimp only
  rw [markM_links, ensure_linksM]
  split
  · rename_i e
    rw [e, List.length_append, List.length_singleton]
  · exact Nat.le_succ _

/-- `linkTo`'s links: the old ones and `y`. -/
theorem mem_linkToM {m : Mem GPow} {x y c p : Nat} (h : p ∈ (m.linkTo x y).links c) :
    p ∈ m.links c ∨ p = y := by
  rw [linkTo_eqM] at h
  dsimp only at h
  rw [markM_links, ensure_linksM] at h
  split at h
  · rename_i e
    rcases List.mem_append.1 h with h | h
    · exact .inl (e ▸ h)
    · exact .inr (List.mem_singleton.1 h)
  · exact .inl h

theorem linkTo_usedM (m : Mem GPow) (x y : Nat) : m.used ≤ (m.linkTo x y).used := by
  rw [linkTo_eqM]
  show m.used ≤ (markM (m.ensure x) x).used
  rw [markM_used]
  unfold Mem.ensure
  split
  · show m.used ≤ x + 1
    omega
  · exact le_rfl

variable [Host] {k : Nat} {c : MCtx} {h : MHalf} {x y : UInt32} {x1 : Mem GPow}

/-! ## The push on the `Mem` -/

/-- **The push**: from the half's hash to its end, `y` on `x`'s links. -/
theorem push_stageM (hp : Placed MemLink.code k)
    (W : MHalfWalks MemLink.code (jumpTable MemLink.code) h)
    (hK : ∀ env : Env, (h.k9 = true → env.regs .r9 = foldC) → h.mK.eval env = foldC)
    (WL : Walks MemLink.code (jumpTable MemLink.code) memCuts h.L) (P : c.Pre)
    (hreh : LinksRehashKept c.rt c.S) (hgo : GrowOneAbortFor u32GrowOneLabel 4 4 c.rt c.S)
    (hlen : (x1.links x.toNat).length ≤ 2 ^ 59) (st : MachineState) (hA : AtM c h k h.hash x y x1 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ σ2 h2, MB c σ2 h2 { x1 with
          links := fun k ↦ if k = x.toNat then x1.links x.toNat ++ [y.toNat] else x1.links k }
          st'.data.dmem ∧
        Body (c.lctx h.L) x y foldC st'.data ∧
        (h.L.last = false → reg st'.data .r14 = c.ma) ∧ st'.pc = Host.addrOf (k + h.L.fin)) ∨
      AllocAbort st') st := by
  obtain ⟨σ1, h1, B, Rg, hpc⟩ := hA
  obtain ⟨-, hsz, ho, hpl⟩ := MHalf.wf_facts W.wf
  have G : (c.lctx h.L).Geo := P.geo hsz (by rw [ho, hsz]; decide) hpl
  obtain ⟨g, mp, lvh, H, hg, hmp, hlv⟩ := B.links P hsz ho hpl
  -- The registers of the probe.
  let env := lenv c.F c.ma 768 st.data [] []
  have hwf : env.WFRo := lenv_wf (B.base P) (by simp) (fun i hi ↦ absurd hi (by simp))
  have hm : Match env (bodyS 768 [] []) st.data := match_body (rs := []) (noSelf := false) trivial
    Rg.rsp (fun _ ↦ Rg.r14) trivial trivial trivial trivial
  refine walk_exp hp W.hash hwf ⟨trivial, trivial⟩ hpc hm ⟨fun S hS st1 hm1 _ hpc1 ↦ ?_, trivial⟩
  have O1 := OkAt.of hm1 hS
  have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq_ro hwf O1.mem
  have hc0 : (Sym.reg .rdx).eval env = BitVec.ofNat 64 x.toNat := Rg.rdx
  have hKe : h.mK.eval env = foldC := hK env Rg.r9
  have hash := eval_hashY (env := env) hKe hc0
  have T : TabRegs (c.lctx h.L) h1.ctrl g x st1.data := by
    refine ⟨(O1.r14 rfl).trans lenv_base1, ?_, ?_, ?_, ?_⟩
    · rw [O1.rv (.rax, .load 1 h.L.o 8) (by simp)]
      refine (load_eval (v := h1.ctrl.toNat) ?_).trans (Links.toNat_ofNat_toNat _)
      rw [lenv_base1]; exact H.tab.tab.ptr
    · rw [O1.rv (.rcx, .load 1 (h.L.o + 8) 8) (by simp)]
      refine load_eval ?_
      rw [lenv_base1, BitVec.ofNat_add, ← BitVec.add_assoc]
      exact H.tab.tab.mask
    · exact (O1.rv (h.L.hR, hashY h.mK (.reg .rdx)) (by simp)).trans hash
    · rw [O1.rv (h.L.tR, h2Y h.mK (.reg .rdx)) (by simp)]
      show ((h2Y h.mK (.reg .rdx)).eval env).toNat % 256 = _
      rw [eval_h2Y hKe hc0]
      exact Nat.mod_eq_of_lt (ProverAsm.Runtime.HashTable.h2 (foldHash32 x)).toNat_lt
  have Rg1 : Body (c.lctx h.L) x y foldC st1.data :=
    ⟨by rw [O1.rsp, lenv_base0]; rfl, by rw [O1.ks _ (by simp)]; exact Rg.kR,
      by rw [O1.ks _ (by simp)]; exact Rg.yR, fun h9 ↦
        (O1.rv (.r9, h.mK) (by
          have h9' : h.L.k9 = true := h9
          simp [h9'])).trans hKe, hm1.df.trans Rg.df⟩
  refine (push_half (fun _ h ↦ h) hp WL G hreh (fun σ v hc m hm ↦ hgo σ v m ⟨hm, by
    rw [hmp] at hc
    unfold GrowFits
    omega⟩) st1 (hd ▸ H) Rg1 T hpc1
    ((O1.rv (.rsi, hashY h.mK (.reg .rdx)) (by simp)).trans hash)
    (O1.rv (.rdx, .lit 0) (by simp))
    (h2At_of_h2YL hKe hc0 (O1.vr (.mm0, _) List.mem_cons_self))
    (h2At_ones (O1.vr (.mm1, _) (List.mem_cons_of_mem _ List.mem_cons_self)))).mono fun st2 h2 ↦ ?_
  rcases h2 with ⟨σ2, ctrl2, g2, lvh2, hs, H2, Rg2, h142, hpc2⟩ | h2
  swap
  · exact .inr h2
  refine .inl ⟨σ2, { h1 with ctrl := ctrl2, t := segT g2, lv := gBlocks g2 lvh2 }, ?_, Rg2, h142, hpc2⟩
  -- No entry is empty, the table is allocated.
  have hne0 : ∀ i ≤ g.mask, g.Full i → g.val i ≠ [] := by
    have := B.on.full.mem.links.nonempty
    rw [← hg] at this
    exact this
  have hne : ∀ i ≤ g2.mask, g2.Full i → g2.val i ≠ [] := fun i hi hf ↦ by
    have h' := H2.tab.rep.full i hi hf
    split at h'
    · rw [← Option.some.inj h']; simp
    · obtain ⟨j, hj, hfj, -, hvj⟩ := full_of_key H.tab.rep h'
      rw [← hvj]; exact hne0 j hj hfj
  have hm2 : g2.mask ≠ 0 := by
    obtain ⟨i, hi, hf, -⟩ := full_of_key H2.tab.rep (k := x)
      (v := linksOf mp x.toNat ++ [y.toNat]) (by simp)
    exact H2.mask_ne hi hf
  have B2 := B.push P hsz ho hd H hg hlv hs H2 hne hm2
  rw [linksOf_set, hmp] at B2
  exact B2

/-- **A half**: from the comparison with `used` to the half's end at `linkTo x y`. -/
theorem half_stageM (hp : Placed MemLink.code k)
    (W : MHalfWalks MemLink.code (jumpTable MemLink.code) h)
    (hK : ∀ env : Env, (h.k9 = true → env.regs .r9 = foldC) → h.mK.eval env = foldC)
    (WL : Walks MemLink.code (jumpTable MemLink.code) memCuts h.L) (P : c.Pre)
    (hg : MemGrowRun c.rt c.S) (hreh : LinksRehashKept c.rt c.S)
    (hgo : GrowOneAbortFor u32GrowOneLabel 4 4 c.rt c.S) (hlen : (x1.links x.toNat).length ≤ 2 ^ 59)
    (hlk : x1.used ≤ x.toNat → ∀ c', ∀ p ∈ x1.links c', p ≤ x.toNat) (st : MachineState)
    (hdi : h.ent = true → reg st.data .rdi = c.ma) (hA : AtM c h k h.cov x y x1 st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ σ2 h2, MB c σ2 h2 (x1.linkTo x.toNat y.toNat)
          st'.data.dmem ∧ Body (c.lctx h.L) x y foldC st'.data ∧
        (h.L.last = false → reg st'.data .r14 = c.ma) ∧ st'.pc = Host.addrOf (k + h.L.fin)) ∨
      AllocAbort st') st := by
  refine (cov_stage hp W P hg hlk st hdi hA).bind fun st1 h1 ↦ ?_
  rcases h1 with h1 | h1
  swap
  · exact .done _ (.inr h1)
  refine (cell_stage hp W P st1 (used_ensure x1 x.toNat) h1).bind fun st2 h2 ↦ ?_
  rw [linkTo_eqM]
  exact push_stageM hp W hK WL P hreh hgo (by rw [markM_links, ensure_linksM]; exact hlen) st2 h2

/-! ## The entry -/

/-- **The entry**: the saved registers pushed, the arguments moved. -/
theorem entry_stageM (hp : Placed MemLink.code k) (P : c.Pre)
    (hx : x.toNat = u32Arg c.m0 .rsi) (hy : y.toNat = u32Arg c.m0 .rdx) :
    Eventually (step1 Host.exe) (fun st' ↦ AtM c mhalfA k 12 x y c.x st' ∧
      reg st'.data .rdi = c.ma) ⟨c.m0, Host.addrOf (k + 0)⟩ := by
  have hT := P.S_le
  have htop := P.top
  have hF := P.F_toNat
  have O := P.on
  have hstk : ∀ {p}, scratchRet c.m0 (c.S + 64) p → (c.m0.dmem.get? p).isSome := fun hp' ↦
    SegWalk.mapped_byte O.rt.1.2.2 hp'
  have hbase : Base c.F c.ma 768 c.m0.dmem := by
    refine ⟨fun i hi ↦ hstk (P.frame_stack hi), by unfold NoWrap frameBytes; omega, O.mapped,
      O.noWrap, ?_⟩
    have := O.stack _ List.mem_cons_self
    unfold Apart at this ⊢
    unfold frameBytes
    rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le hT] at this
    dsimp only [memBytes] at this
    omega
  let env := lenv c.F c.ma 768 c.m0 [] []
  have hwf : env.WFRo := lenv_wf hbase (by simp) (fun i hi ↦ absurd hi (by simp))
  have hm : Match env (entS 768) c.m0 :=
    (((match_ofMachine_ro (m := c.m0) (regions := [(c.F, frameBytes), (c.ma, 768)])
      (vars := fun _ ↦ 0) (ret := 0) (ro := []) (sregions := [frameBytes, 768])
      (known := [(.rsp, .ptr 0 64), (.rdi, .ptr 1 0)]) (labels := []) (bounds := []) (aliases := [])
      (by simp [RegionsOk]) ⟨c.R_eq, by
        show reg c.m0 .rdi = env.base 1 + BitVec.ofInt 64 0
        rw [lenv_base1, ofInt0], trivial⟩ trivial trivial
      trivial).withVReg .mm0 (vecOk_vreg .mm0)).withVReg .mm1 (vecOk_vreg .mm1)
        |>.withVReg .mm2 (vecOk_vreg .mm2)).withVReg .mm3 (vecOk_vreg .mm3)
  refine walk_exp (st := ⟨c.m0, Host.addrOf (k + 0)⟩) hp ment_walk hwf ⟨trivial, trivial⟩ rfl hm
    ⟨fun S hS st1 hm1 _ hpc1 ↦ ?_, trivial⟩
  have O1 := OkAt.of hm1 hS
  have hk1 : Kept c.m0.dmem st1.data.dmem := hm1.kept_ro hwf
  have hr0 : env.regions[0]? = some (c.F, frameBytes) := rfl
  -- What the leaf writes: the seven slots.
  let X : BitVec 64 → Prop := fun p ↦ c.F.toNat + 8 ≤ p.toNat ∧ p.toNat < c.F.toNat + 64
  have hw1 : SameOutside c.m0.dmem st1.data.dmem X := fun p hp' ↦
    hm1.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1', h2'⟩ ↦ hp' (by
      rw [O1.mem] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        rw [hr0, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, -⟩ := hb
        dsimp only at h1' h2'
        show _ ∧ _
        omega)
  have hXs : ∀ p, X p → scratch c.m0 (c.S + 64) p := fun p hp' ↦ by
    have hp2 : c.F.toNat + 8 ≤ p.toNat ∧ p.toNat < c.F.toNat + 64 := hp'
    rw [P.scr_iff]; omega
  have hXr : ∀ p, X p → scratchRet c.m0 (c.S + 64) p := fun p hp' ↦ by
    have hp2 : c.F.toNat + 8 ≤ p.toNat ∧ p.toNat < c.F.toNat + 64 := hp'
    rw [P.stack_iff]; omega
  have hrsi : (env.regs .rsi).toNat % 2 ^ 32 = x.toNat := by
    rw [hx]; exact ProverX64V3Clmul.Execute.SegWalk.HeapBase.low32_reg _
  have hrdx : (env.regs .rdx).toNat % 2 ^ 32 = y.toNat := by
    rw [hy]; exact ProverX64V3Clmul.Execute.SegWalk.HeapBase.low32_reg _
  have R1 : SwapRun c.rt (c.S + 64) c.σ c.σ c.ma c.hm c.x (fun _ ↦ False) (c.hm.blocks c.x)
      (c.hm.blocks c.x) [] c.m0 (c.up st1.data.dmem) :=
    SwapRun.writes (m := c.m0) (m' := c.up st1.data.dmem) O (by rw [List.append_nil]) hk1
      (fun p hp' ↦ hw1 p fun h ↦ hp' (.inr (hXs p h))) ⟨fun _ _ ↦ rfl, hk1⟩ P.call.df
  have R1' : SwapRun c.rt (c.S + 64) c.σ c.σ c.ma c.hm c.x c.Wm (c.hm.blocks c.x)
      (c.hm.blocks c.x) [] c.m0 (c.up st1.data.dmem) := {
    df := R1.df
    rt := ⟨R1.rt.1, R1.rt.2.1, R1.rt.2.2.1, fun p hp' ↦ R1.rt.2.2.2.1 p fun h ↦ hp' (h.imp_right
      (Or.imp_right (Or.imp_left fun h ↦ h.elim False.elim .inr))), fun p hp' ↦
      (R1.rt.2.2.2.2.1 p hp').imp_right (Or.imp_right fun h ↦ h.elim False.elim .inr),
      R1.rt.2.2.2.2.2⟩
    wm := fun p hp' ↦ by
      have hnw := O.noWrap
      rcases hp' with hp' | hp'
      · exact inRange_mono hp' (show 728 ≤ memBytes by decide)
      · exact SegWalk.inRange_of_off (o := 736) hnw (show 736 + 8 ≤ memBytes by decide) hp'
    site := fun i hi hp' ↦ by
      have hnw := O.noWrap
      rcases hp' with hp' | hp'
      · refine struct_not_in (i := i) (o := 0) (k := 728) hnw (by unfold memBytes; omega) (by decide)
          (.inr (by omega)) ?_
        rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      · exact struct_not_in (i := i) (o := 736) (k := 8) hnw (by unfold memBytes; omega) (by decide)
          (by omega) hp'
    wmOwn := fun p hp' ↦ by
      have hnw := O.noWrap
      refine (O.region_ok List.mem_cons_self ?_).1
      rcases hp' with hp' | hp'
      · exact inRange_mono hp' (show 728 ≤ memBytes by decide)
      · exact SegWalk.inRange_of_off (o := 736) hnw (show 736 + 8 ≤ memBytes by decide) hp'
    perm := R1.perm
    swap := R1.swap
    src := R1.src
    pos := R1.pos
    apart := R1.apart }
  have hfull : MemFull0 st1.data.dmem c.ma c.hm c.x := O.full_agree fun p hp' ↦ hw1 p fun h ↦ by
    rcases hp' with ⟨r, h', hp'⟩ | ⟨h0, hp'⟩
    · exact (O.region_ok h' hp').2.1 (hXr p h)
    · exact (O.empty_ok h0 hp').2.1 (hXr p h)
  have on1 := R1.pre0 O (hm' := c.hm) (x' := c.x) hfull (by rw [List.append_nil])
    (fun h0 ↦ ⟨h0, rfl⟩) rfl
  have hrbx : reg st1.data .rbx = BitVec.ofNat 64 x.toNat :=
    (O1.rv (.rbx, t32 .rsi) (by simp)).trans (eval_t32 hrsi)
  have hrbp : reg st1.data .rbp = BitVec.ofNat 64 y.toNat :=
    (O1.rv (.rbp, t32 .rdx) (by simp)).trans (eval_t32 hrdx)
  refine .done _ ⟨⟨c.σ, c.hm, ⟨R1', on1, fun h0 ↦ ⟨h0, rfl⟩, fun y' hy' ↦ ?_, fun i hi ↦ ?_⟩,
    ⟨by rw [O1.rsp, lenv_base0]; rfl, ?_, ?_, (O1.rv (.rdx, t32 .rsi) (by simp)).trans
      (eval_t32 hrsi), (O1.r14 rfl).trans lenv_base1, fun h' ↦ (Bool.false_ne_true h').elim,
      hm1.df.trans P.call.df⟩, hpc1⟩, ?_⟩
  · -- A saved register's slot.
    have sl : ∀ (o : Nat) (r : Reg64), o + 8 ≤ frameBytes →
        (∀ j < 8, findWrite 0 (o + j) S.mem = some (.reg r, j)) →
        WordAt st1.data.dmem (c.F + BitVec.ofNat 64 o) 8 (reg c.m0 r).toNat := fun o r h1' h2' ↦
      Links.word_of_write hm1 hr0 h1' h2' rfl (reg c.m0 r).isLt
    simp only [MCtx.saved, List.mem_cons, List.not_mem_nil, or_false] at hy'
    rw [O1.mem] at sl
    rcases hy' with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact sl _ _ (by decide) (by intro j hj; interval_cases j <;> rfl)
  · -- The return address.
    refine hw1 _ fun h' ↦ ?_
    have h2 : c.F.toNat + 8 ≤ (c.R + BitVec.ofNat 64 i).toNat ∧
      (c.R + BitVec.ofNat 64 i).toNat < c.F.toNat + 64 := h'
    have e : (c.R + BitVec.ofNat 64 i).toNat = c.R.toNat + i := toNat_add_of_lt (by omega)
    rw [e] at h2; omega
  · show (reg st1.data .rbx).toNat % 2 ^ 32 = _
    rw [hrbx]; exact ofNat_low32 x
  · show (reg st1.data .rbp).toNat % 2 ^ 32 = _
    rw [hrbp]; exact ofNat_low32 y
  · rw [O1.rv (.rdi, .ptr 1 0) (by simp)]
    show env.base 1 + BitVec.ofInt 64 0 = _
    rw [lenv_base1, ofInt0]

/-- **The second half's start**: `y` moved. -/
theorem mov_stage (hp : Placed MemLink.code k) (P : c.Pre) {σ1 : RtState} {h1 : MemHdrs}
    (st : MachineState) (B : MB c σ1 h1 x1 st.data.dmem)
    (Rg : Body (c.lctx memA) x y foldC st.data) (h14 : reg st.data .r14 = c.ma)
    (hpc : st.pc = Host.addrOf (k + 122)) :
    Eventually (step1 Host.exe) (AtM c mhalfB k 123 y x x1) st := by
  let env := lenv c.F c.ma 768 st.data [] []
  have hwf : env.WFRo := lenv_wf (B.base P) (by simp) (fun i hi ↦ absurd hi (by simp))
  have hm : Match env (bodyS 768 [] []) st.data := match_body (rs := []) (noSelf := false) trivial
    Rg.rsp (fun _ ↦ h14) trivial trivial trivial trivial
  refine walk_exp hp mmov_walk hwf ⟨trivial, trivial⟩ hpc hm ⟨fun S hS st1 hm1 _ hpc1 ↦ ?_, trivial⟩
  have O := OkAt.of hm1 hS
  have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq_ro hwf O.mem
  have hy : (env.regs .rbp).toNat % 2 ^ 32 = y.toNat := Rg.yR
  refine .done _ ⟨σ1, h1, hd ▸ B, ⟨by rw [O.rsp, lenv_base0]; rfl, ?_, ?_,
    (O.rv (.rdx, t32 .rbp) (by simp)).trans (eval_t32 hy), (O.r14 rfl).trans lenv_base1,
    fun _ ↦ (O.ks .r9 (by simp)).trans (Rg.r9 rfl), hm1.df.trans Rg.df⟩, hpc1⟩
  · show (reg st1.data .rbp).toNat % 2 ^ 32 = _
    rw [O.ks .rbp (by simp)]; exact Rg.yR
  · show (reg st1.data .rbx).toNat % 2 ^ 32 = _
    rw [O.ks .rbx (by simp)]; exact Rg.kR

/-! ## The exit -/

/-- **The exit**: the saved registers popped, back at the return address. -/
theorem exit_stageM (hp : Placed MemLink.code k) (P : c.Pre) {σ1 : RtState} {h1 : MemHdrs}
    (st : MachineState) (B : MB c σ1 h1 x1 st.data.dmem) (hrsp : rspOf st.data = c.F + 8#64)
    (hdf : st.data.df = false) (hlt : ∀ c', ∀ p ∈ x1.links c', p < x1.used)
    (hpc : st.pc = Host.addrOf (k + 230)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = retOf c.m0 ∧
      rspOf st'.data = rspOf c.m0 + 8#64 ∧ MemCallPost c.rt (c.S + 64) c.σ c.ma c.hm c.x c.tb x1
        (fun _ ↦ False) [] (fun _ _ ↦ True) c.m0 st'.data) st := by
  have hT := P.S_le
  have htop := P.top
  have hF := P.F_toNat
  let env := lenv c.F c.ma 768 st.data [] []
  have hwf : env.WFRo := lenv_wf (B.base P) (by simp) (fun i hi ↦ absurd hi (by simp))
  have hm : Match env (exitS 768) st.data := match_body (rs := []) (noSelf := true) trivial hrsp
    (fun h' ↦ absurd h' (by decide)) trivial trivial trivial trivial
  refine walk_exp hp mexit_walk hwf ⟨trivial, trivial⟩ hpc hm ⟨fun S hS st1 hm1 _ hpc1 ↦ ?_, trivial⟩
  have O := OkAt.of hm1 hS
  have hd : st1.data.dmem = st.data.dmem := hm1.dmem_eq_ro hwf O.mem
  have pop : ∀ y ∈ MCtx.saved, (y.2, Sym.load 0 y.1 8) ∈ [(Reg64.rbx, Sym.load 0 16 8),
      (.r12, .load 0 24 8), (.r13, .load 0 32 8), (.r14, .load 0 40 8), (.r15, .load 0 48 8),
      (.rbp, .load 0 56 8)] → reg st1.data y.2 = reg c.m0 y.2 := fun y hy hmem ↦ by
    refine (O.rv _ hmem).trans ?_
    refine (load_eval (v := (reg c.m0 y.2).toNat) ?_).trans (Links.toNat_ofNat_toNat _)
    rw [lenv_base0]; exact B.saves y hy
  have hsv : ∀ r, calleeSaved r = true → st1.data.regs.get64 r = c.m0.regs.get64 r := by
    intro r hr
    cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
    · exact pop (16, .rbx) (by simp [MCtx.saved]) (by simp)
    · exact pop (56, .rbp) (by simp [MCtx.saved]) (by simp)
    · exact pop (24, .r12) (by simp [MCtx.saved]) (by simp)
    · exact pop (32, .r13) (by simp [MCtx.saved]) (by simp)
    · exact pop (40, .r14) (by simp [MCtx.saved]) (by simp)
    · exact pop (48, .r15) (by simp [MCtx.saved]) (by simp)
  have R := B.run
  have R' : SwapRun c.rt (c.S + 64) c.σ σ1 c.ma c.hm c.x c.Wm (c.hm.blocks c.x) (h1.blocks x1) []
      c.m0 st1.data := {
    df := hm1.df.trans hdf
    rt := ⟨⟨hsv, fun p hp' ↦ by rw [hd]; exact R.rt.1.2 p hp'⟩, by rw [hd]; exact R.rt.2.1,
      by rw [hd]; exact R.rt.2.2.1, fun p hp' ↦ by rw [hd]; exact R.rt.2.2.2.1 p hp',
      R.rt.2.2.2.2.1, by rw [hd]; exact R.rt.2.2.2.2.2⟩
    wm := R.wm
    site := R.site
    wmOwn := R.wmOwn
    perm := R.perm
    swap := R.swap
    src := R.src
    pos := R.pos
    apart := R.apart }
  refine .done _ ⟨?_, ?_, R'.post P.on B.on hd.symm hlt B.emp trivial⟩
  · -- The return address is the entry's.
    rw [show st1.pc = Int64.ofBitVec ((Sym.load 0 64 8).eval env) from hpc1]
    have hget : ∀ j < 8, c.m0.dmem.get? (rspOf c.m0 + BitVec.ofNat 64 j) =
        some ((c.m0.dmem.get? (rspOf c.m0 + BitVec.ofNat 64 j)).getD 0) := fun j hj ↦ by
      have : (c.m0.dmem.get? (rspOf c.m0 + BitVec.ofNat 64 j)).isSome := by
        refine SegWalk.mapped_byte P.on.rt.1.2.2 (P.stack_iff.2 ?_)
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

/-! ## The contract -/

/-- **`Mem::link` meets `MemLinkSpec`** with 64 bytes of stack above its callees' `S`, from
`Mem::grow`'s run on the `Mem`. -/
theorem mem_link_spec_of {k : Nat} (hp : Placed MemLink.code k) {rt : Runtime} {S : Nat}
    (hg : MemGrowRun rt S) (hreh : LinksRehashKept rt S)
    (hgo : GrowOneAbortFor u32GrowOneLabel 4 4 rt S) : MemLinkSpec rt (S + 64) := by
  intro σ hm x0 tb m0 hpre
  let c : MCtx := ⟨rt, S, σ, hm, x0, tb, m0⟩
  have P : c.Pre := ⟨hpre.1, hpre.2.1⟩
  have hlen : ∀ k, (x0.links k).length < 2 ^ 59 := hpre.2.2
  let x : UInt32 := UInt32.ofBitVec ((reg m0 .rsi).setWidth 32)
  let y : UInt32 := UInt32.ofBitVec ((reg m0 .rdx).setWidth 32)
  have hx : x.toNat = u32Arg c.m0 .rsi := rfl
  have hy : y.toNat = u32Arg c.m0 .rdx := rfl
  have hlt : ∀ c', ∀ p ∈ x0.links c', p < x0.used := P.call.held.full.linksLt
  rw [show Kraken.label! memLinkLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  refine (entry_stageM hp P hx hy).bind fun st1 ⟨A1, hdi⟩ ↦ ?_
  refine (half_stageM (h := mhalfA) hp mhalfA_walks (fun _ _ ↦ kY_eval) memA_walks P hg hreh hgo (hlen _).le
    (fun hu c' p hp' ↦ Nat.le_of_lt (Nat.lt_of_lt_of_le (hlt c' p hp') hu)) st1 (fun _ ↦ hdi)
    A1).bind fun st2 h2 ↦ ?_
  rcases h2 with ⟨σ2, h2, B2, R2, h142, hpc2⟩ | h2
  swap
  · exact .done _ (.inr h2)
  refine (mov_stage hp P st2 B2 R2 (h142 rfl) hpc2).bind fun st3 A3 ↦ ?_
  refine (half_stageM (h := mhalfB) hp mhalfB_walks (fun _ h9 ↦ h9 rfl) memB_walks P hg hreh hgo
    ((linkTo_len _ _ _ _).trans (hlen _))
    (fun hu c' p hp' ↦ ?_) st3 (fun h' ↦ (Bool.false_ne_true h').elim) A3).bind fun st4 h4 ↦ ?_
  · -- The first half's new link is to `y` itself.
    rcases mem_linkToM hp' with hp' | rfl
    · exact Nat.le_of_lt (Nat.lt_of_lt_of_le (hlt c' p hp') ((linkTo_usedM _ _ _).trans hu))
    · exact le_rfl
  rcases h4 with ⟨σ4, h4, B4, R4, -, hpc4⟩ | h4
  swap
  · exact .done _ (.inr h4)
  refine (exit_stageM hp P st4 B4 R4.rsp R4.df (linksLt_link hlt x.toNat y.toNat) hpc4).mono
    fun st5 ⟨e1, e2, e3⟩ ↦ .inl ⟨e1, e2, ?_⟩
  show MemCallPost rt (S + 64) σ (reg m0 .rdi) hm x0 tb
    (x0.link (u32Arg m0 .rsi) (u32Arg m0 .rdx)) (fun _ ↦ False) [] (fun _ _ ↦ True) m0 st5.data
  rw [show u32Arg m0 .rsi = x.toNat from rfl, show u32Arg m0 .rdx = y.toNat from rfl]
  exact e3

/-- **`Mem::link` meets `MemLinkSpec`**, from the contracts of `Mem::grow` on its page table, of the
links' `reserve_rehash` and of `RawVec<u32>::grow_one`. -/
theorem mem_link_spec {k : Nat} (hp : Placed MemLink.code k) {rt : Runtime} {T : Nat}
    (hg : Grow.GrowSpec rt T) (hreh : LinksRehashKept rt (T + Grow.growFrame))
    (hgo : GrowOneAbortFor u32GrowOneLabel 4 4 rt (T + Grow.growFrame)) :
    MemLinkSpec rt (T + Grow.growFrame + 64) :=
  mem_link_spec_of hp (fun σ hm x tb ↦ memGrow_run hg σ hm x tb) hreh hgo

#guard_axioms mem_link_spec

end

end ProverX64V3Clmul.Execute.Links
