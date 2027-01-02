module

public import ProverAsm.Bus.X64.Table.Small.Front
import ProverAsm.Heavy

/-!
# `message_small`: its two blocks of vectors

`st_align`: the call for a block of 64-byte alignment. `lo_loop` and `hi_loop`: each column's lower rows, and its upper ones, padded with zeros, go to a vector of the second and of the third block.
-/

namespace ProverAsm.Bus.X64.Table.Small

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverAsm.FieldE
open ProverAsm.Statement.Commit (off)
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Statement.Bus.X64 (messageSmallAVtableLabel messageSmallBVtableLabel messageSmallCVtableLabel)
open ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.RowsSums (Term den limb limbN)
open ProverAsm.Bus.X64.Table.Fold
open ProverX64V3Clmul.Bus.TableSumcheckMessageSmall (code)

@[expose] public section

/-- Column `c`'s lower rows, and its upper ones, padded. -/
def loF (y : Dt) (c : Nat) : Nat → F192 := padF y.half (y.sF c)
def hiF (y : Dt) (c : Nat) : Nat → F192 := padF y.half fun i ↦ y.sF c (y.half + i)

end

public section

theorem fnL_pc [Host] {kf : Nat} (hf : Placed fnCode kf) : Kraken.label! fnL = Host.addrOf (kf + 0) := hf.label (j := 0) rfl

theorem argA_eq (m0 : MachineData) : fB m0 + 1448#64 = argA m0 := by unfold fB argA; bv_omega

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 σ : RtState} {m0 : MachineData} {Q : BitVec 64} {y : Dt} {k kf ka kb kc : Nat} {bs : List (BitVec 64 × Nat)} {ws : List (Nat × BitVec 64)} {st : MachineState}
  {R : MachineState → Prop} {q1 q2 q3 : BitVec 64}

/-- **The call for a block of vectors**, whose address goes to `br`, or zero. -/
theorem st_align (X : Ctx rt S Sr σ0 m0 Q y k kf ka kb kc) (P : Pt rt S σ0 m0 Q σ bs 0 (ws1 m0 Q y q1) st.data) (hpc : st.pc = Kraken.label! "posix_memalign") {i j : Nat}
    (hret : retOf st.data = Host.addrOf (k + i)) (hdi : reg st.data .rdi = fB m0 + 248#64) (hsi : reg st.data .rsi = 64#64) (hdx : reg st.data .rdx = BitVec.ofNat 64 (192 * y.w)) {br : Reg64}
    (hok : goS (gotP "free" 8 (frL [])) [j] i (.at j) 0 [br] [(.rsp, .ptr 0 8), (br, .load 0 248 8)] [] [(failB, true)] [] [] = true)
    (hko : goS (gotP "free" 8 (frL [])) [j] i (.at j) 0 [br] [(.rsp, .ptr 0 8), (br, .lit 0)] [] [(failB, false)] [] [] = true)
    (bad : ∀ σ' st', Pt rt S σ0 m0 Q σ' bs 8 (ws1 m0 Q y q1) st'.data → st'.pc = Host.addrOf (k + j) → reg st'.data br = 0 → Host.refuses → Eventually (step1 Host.exe) R st')
    (ok : ∀ σ' st' q, Pt rt S σ0 m0 Q σ' ((q, 192 * y.w) :: bs) 8 (ws1 m0 Q y q1) st'.data → st'.pc = Host.addrOf (k + j) → reg st'.data br = q → q ≠ 0 → q.toNat % 64 = 0 →
      (∀ r, calleeSaved r = true → r ≠ br → st'.data.regs.get64 r = st.data.regs.get64 r) → (∀ a, InRegions bs a → st'.data.dmem.get? a = st.data.dmem.get? a) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have h0 := X.w0
  have hw := X.I.wLt
  have hk : offsOk [(0, 8), (248, 256)] ((ws1 m0 Q y q1).map (·.1)) = true := ok1 (by decide)
  have hsp := base_eq P.rsp
  have rg : ∀ {r : Reg64}, calleeSaved r = true → r ≠ br → r ∉ [br] := fun _ h ↦ by simpa using h
  refine memalign_run X.memalign X.E X.hSr P.run hpc hsp (o := 248) (by decide) (by decide) hdi hsi (n := 192 * y.w) (by rw [hdx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]) (by omega) (fun σ' st' c r hz why ↦ ?_)
    fun σ' st' q c r hz hq ha hW ↦ ?_
  · have P' := P.call X.E X.hSr c r (fun _ h ↦ h.elim) hk (fun _ h ↦ h)
    refine P'.to (sp' := 8) (ws' := ws1 m0 Q y q1) X.E X.hp (c.pc.trans hret) hko free_mem (by decide) (fun env ev ↦ bad1 ?_) (by simp) (by decide) (ok1 (by decide)) (fun _ h ↦ h) fun st2 _ _ P2 _ hs h1 _ ↦
      bad σ' st2 P2 hs (h1 (br, .lit 0) (by simp)) why
    rw [failB_ev, ev.reg]
    simpa using hz
  · have P' := P.call X.E X.hSr c r (fun a ha ↦ .inl (by rw [← hdi]; exact ha)) hk (fun _ h ↦ h)
    have hq' : fw m0 st'.data 248 = q := by
      have h1 := wAt_of_wordAt (d := st'.data.dmem) (a := reg st.data .rdi) (o := 0) (by rw [off, BitVec.add_zero]; exact hW)
      have := h1.word
      rw [BitVec.add_zero, hdi, BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
      exact this
    refine P'.to (sp' := 8) (ws' := ws1 m0 Q y q1) X.E X.hp (c.pc.trans hret) hok free_mem (by decide) (fun env ev ↦ bad1 ?_) (by simp) (by decide) (ok1 (by decide)) (fun _ h ↦ h) fun st2 env ev P2 D hs h1 _ ↦
      ok σ' st2 q P2 hs ((h1 (br, .load 0 248 8) (by simp)).trans ((ev.load 248 (by decide)).trans hq')) hq ha (fun r h2 h3 ↦ (D.regs r (rg h2 h3)).trans (c.regs r h2)) fun a ha ↦
        (blk_did X.E P'.run D (by decide) (by obtain ⟨b, hb, h⟩ := ha; exact ⟨b, List.mem_cons_of_mem _ hb, h⟩) id).trans (blk_call X.E X.hSr P c ha fun hn ↦ ?_)
    · rw [failB_ev, ev.reg, show (st'.data.regs.get64 .rax).setWidth 32 = 0#32 from hz]
      rfl
    · have hB := X.E.fbN
      have e1 : (fB m0 + 248#64).toNat = _ := X.E.fAt (o := 248) (by decide)
      rw [hdi] at hn
      have := (NativeRustcX64.Sym.inRange_iff (by rw [e1]; omega)).1 hn
      exact P.run.offStack X.E (.inr ha) (X.E.fScr (by omega) (by omega))

/-- **One vector stored** at `q + 192 c`, from the eight scalars in the frame. -/
theorem store_step (X : Ctx rt S Sr σ0 m0 Q y k kf ka kb kc) (P : Pt rt S σ0 m0 Q σ bs 8 (ws1 m0 Q y q1) st.data) {i j c : Nat} (hpc : st.pc = Host.addrOf (k + i)) {r : Reg64}
    (hck : goS (vsP r) [j] i (.at j) 0 [] [(.rsp, .ptr 0 8)] [] [] (esTab 0 248) (vecTab 1 0 (·)) = true) {q : BitVec 64} (hq : (q, 192 * y.w) ∈ bs) (ha : q.toNat % 64 = 0) (hc : c < y.w)
    (hr : reg st.data r = q) (h14 : reg st.data .r14 = BitVec.ofNat 64 (192 * c)) {f : Nat → F192} (v : EsW st.data.dmem (fB m0 + 248#64) f)
    (cont : ∀ st', Pt rt S σ0 m0 Q σ bs 8 (ws1 m0 Q y q1) st'.data → st'.pc = Host.addrOf (k + j) → (∀ r, st'.data.regs.get64 r = st.data.regs.get64 r) → VecW st'.data.dmem (off q (192 * c)) f →
      (∀ a, InRegions bs a → ¬ InRange (off q (192 * c)) 192 a → st'.data.dmem.get? a = st.data.dmem.get? a) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have E := X.E
  have hg := P.run.good E
  have nwq : NoWrap q (192 * y.w) := P.run.nw hq
  have oD : WObj (cx S σ0 m0 Q bs st.data.dmem) (off q (192 * c)) 192 := (P.run.wobj hq (by omega)).part (by decide) (by omega)
  let rs : List (BitVec 64 × Nat) := [(off q (192 * c), 192)]
  have hrg : Rgs (cx S σ0 m0 Q bs st.data.dmem) (vsP r) ((fB m0, 1448) :: rs) := by
    refine ⟨rfl, by simp [vsP], fun i a n h0 hb hro ↦ ?_, fun i a n h0 hb hro ↦ ?_, fun i a n i' a' n' h0 h0' hne hb hb' hro hro' ↦ ?_⟩
    · exact absurd hro (by simp [vsP])
    · have hi : i < 2 := (List.getElem?_eq_some_iff.1 hb).1
      interval_cases i
      cases hb
      exact oD
    · have hi : i < 2 := (List.getElem?_eq_some_iff.1 hb).1
      have hi' : i' < 2 := (List.getElem?_eq_some_iff.1 hb').1
      omega
  have hwf : ((vsP r).env ((fB m0, 1448) :: rs) st.data).WFRo := hrg.wf hg (Kept.refl _)
  have ev := P.ev (k := k) E hrg 0
  have o0 : ∀ a : BitVec 64, off a 0 = a := fun a ↦ by simp [off]
  have hal : (off q (192 * c)).toNat % 32 = 0 := off_al nwq hc (by omega)
  have hS : PSt (vsP r) ((fB m0, 1448) :: rs) k i st.data [] (limbN f) (esTab 0 248) st := by
    refine hrg.start hg (Kept.refl _) hpc ⟨rfl, rfl, trivial⟩ (fun _ hm ↦ by cases hm) ?_ ?_ ?_ (fun _ hm ↦ by cases hm) (fun _ hm ↦ by cases hm) fun e he ↦ ?_
    · simp only [vsP, List.mem_singleton, forall_eq]
      exact P.rsp
    · simp only [vsP, List.mem_singleton, forall_eq]
      exact align32 rfl hal
    · simp only [vsP, List.mem_singleton, forall_eq]
      have e1 : (Sym.bin .add .W64 (.reg r) (.reg .r14)).eval ((vsP r).env ((fB m0, 1448) :: rs) st.data) = reg st.data r + reg st.data .r14 := by
        simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]; rfl
      refine e1.trans ?_
      rw [hr, h14]
      exact (BitVec.add_zero _).symm
    · obtain ⟨l, hl, he⟩ := List.mem_flatMap.1 he
      obtain ⟨c', hc', rfl⟩ := List.mem_map.1 he
      have hl := List.mem_range.1 hl
      have hc' := List.mem_range.1 hc'
      rw [den_nm _ _ hc', Ph.at_mem (n := 1448) (a := fB m0) hwf rfl (by omega), ← (v l hl c' hc').word, BitVec.add_assoc, show (248#64 : BitVec 64) = BitVec.ofNat 64 248 from rfl, ← BitVec.ofNat_add,
        ← Nat.add_assoc]
  refine hS.toS (L := []) (W := InRange (off q (192 * c)) 192) X.hp hrg hg hck no_bad (fun q hq h0 ↦ ?_) ?_ fun st' D hs h1 _ h3 hwf' ↦ ?_
  · rw [List.mem_singleton.1 hq] at h0
    exact absurd h0 (by decide)
  · simp only [vsP, List.mem_singleton, forall_eq]
    intro _ a n hb u h3 h4
    cases hb
    unfold InRange
    bv_omega
  have hW : ∀ a, InRange (off q (192 * c)) 192 a → InRange q (192 * y.w) a := fun a ha ↦ in_part nwq hc ha
  refine cont st' (P.did E D (by simp) (fun a ha ↦ .inr ⟨_, hq, hW a ha⟩) ((h1 (.rsp, .ptr 0 8) (by simp)).trans (ev.ptr 8)) (ok1 (by decide)) (fun _ h ↦ h)) hs (fun r ↦ D.regs r (by simp)) ?_
    fun a ha hn ↦ blk_did E P.run D (by simp) ha hn
  have := vecW_of_tab (t := fun l c ↦ nmT (3 * l + c)) (o := 0) hwf' (r := 1) (n := 192) rfl (by decide) h3 fun l _ c hc ↦ den_nm _ _ hc
  rwa [o0] at this

omit [Host] in
/-- Every byte of a part is one of the block. -/
theorem part_in {q a : BitVec 64} {c : Nat} (hw : NoWrap q (192 * y.w)) (hq : (q, 192 * y.w) ∈ bs) (hc : c < y.w) (ha : InRange (off q (192 * c)) 192 a) : InRegions bs a :=
  ⟨_, hq, in_part hw hc ha⟩

omit [Host] in
theorem vecs_same {d d' : DataMem} {q : BitVec 64} {n w : Nat} {f : Nat → Nat → F192} (hw : NoWrap q (192 * w)) (hn : n ≤ w) (hd : ∀ a, InRange q (192 * w) a → d'.get? a = d.get? a) (h : Vs d q n f) :
    Vs d' q n f := fun c hc ↦ (h c hc).of_agree fun i hi ↦ hd _ (in_part hw (by omega) (ProverAsm.Runtime.inRange_add hi))

omit [Host] in
theorem vecs_next {d d' : DataMem} {q : BitVec 64} {c w : Nat} {f : Nat → Nat → F192} (hw : NoWrap q (192 * w)) (hc : c < w)
    (hd : ∀ a, InRange q (192 * w) a → ¬ InRange (off q (192 * c)) 192 a → d'.get? a = d.get? a) (h : Vs d q c f) (v : VecW d' (off q (192 * c)) (f c)) : Vs d' q (c + 1) f := fun c' hc' ↦ by
  by_cases he : c' = c
  · exact he ▸ v
  · exact (h c' (by omega)).of_agree fun i hi ↦ hd _ (in_part hw (by omega) (ProverAsm.Runtime.inRange_add hi)) (vec_apart hw hc (by omega) (Ne.symm he) hi)

/-- Two live blocks share no byte. -/
theorem Run.apart {d : MachineData} {b b' : BitVec 64 × Nat} {l : List (BitVec 64 × Nat)} (h : Run rt S σ0 m0 Q σ bs d) (he : bs = b :: l) (hb : b' ∈ l) : Apart b.1 b.2 b'.1 b'.2 := by
  have h1 := h.rt.rtAt.2.1.2.1
  rw [LiveDisjoint, h.live, he, List.cons_append] at h1
  exact (List.pairwise_cons.1 h1).1 _ (List.mem_append_left _ hb)

omit [Host] in
theorem not_both {a b p : BitVec 64} {n m : Nat} (h : Apart a n b m) (ha : NoWrap a n) (hb : NoWrap b m) (h1 : InRange a n p) : ¬ InRange b m p := fun h2 ↦ by
  have e1 := (NativeRustcX64.Sym.inRange_iff ha).1 h1
  have e2 := (NativeRustcX64.Sym.inRange_iff hb).1 h2
  unfold Apart at h
  omega

/-- The environment of a call of `try_from_fn` whose first word is the row's address. -/
theorem row_addr {c : Nat} {env : Env} {d : MachineData} (P : Pt rt S σ0 m0 Q σ bs 8 (ws1 m0 Q y q1) d) (ev : Ev m0 d env) (h : reg d .r14 = BitVec.ofNat 64 (192 * c)) : rowS.eval env = off q1 (192 * c) := by
  show BinOp.apply .add .W64 (env.regs .r14) (env.load 0 8 8) = _
  rw [ev.reg, ev.load 8 (by decide), P.wds (8, q1) List.mem_cons_self, show d.regs.get64 .r14 = _ from h]
  simp only [BinOp.apply, low_W64, ext_W64]
  exact BitVec.add_comm _ _

/-- **At the head of the loop over the lower rows**, `c` vectors stored. -/
structure LoSt (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (Q : BitVec 64) (y : Dt) (k : Nat) (σ : RtState) (q1 q2 : BitVec 64) (c : Nat) (st : MachineState) : Prop where
  P : Pt rt S σ0 m0 Q σ [(q2, 192 * y.w), (q1, 192 * y.w)] 8 (ws1 m0 Q y q1) st.data
  pc : st.pc = Host.addrOf (k + 135)
  al : q2.toNat % 64 = 0
  rbx : reg st.data .rbx = Q
  r12 : reg st.data .r12 = argA m0
  r13 : reg st.data .r13 = q2
  r15 : reg st.data .r15 = fB m0 + 64#64
  rbp : reg st.data .rbp = BitVec.ofNat 64 (y.w - c)
  r14 : reg st.data .r14 = BitVec.ofNat 64 (192 * c)
  rows : Rows y q1 st.data.dmem y.w
  lo : Vs st.data.dmem q2 c (loF y)

/-- The row `c` for a closure. -/
theorem Pt.rowAt (X : Ctx rt S Sr σ0 m0 Q y k kf ka kb kc) {d : MachineData} (P : Pt rt S σ0 m0 Q σ bs 0 ws d) (hq : (q1, 192 * y.w) ∈ bs) {c : Nat} (hc : c < y.w) (h : Rows y q1 d.dmem y.w) :
    RowAt (yc S m0 d) (off q1 (192 * c)) 8 (y.sF c) := by
  have nwq : NoWrap q1 (192 * y.w) := P.run.nw hq
  have oD : WObj (cx S σ0 m0 Q bs d.dmem) (off q1 (192 * c)) 192 := (P.run.wobj hq (by omega)).part (by decide) (by omega)
  exact P.yRow X.E X.hS oD.1 (h c hc) fun i hi ↦ P.run.offStack X.E (.inr (part_in nwq hq hc (ProverAsm.Runtime.inRange_add hi)))

theorem Ctx.oH (X : Ctx rt S Sr σ0 m0 Q y k kf ka kb kc) : SObj S σ0 m0 Q (argA m0) 8 := by
  have h := X.I.args
  have h1 := h.1
  unfold NoWrap at h1
  exact ⟨by unfold NoWrap; omega, by decide, fun i hi ↦ h.2.2 i (by omega)⟩

/-- **One vector of lower rows.** -/
theorem lo_body (X : Ctx rt S Sr σ0 m0 Q y k kf ka kb kc) {c : Nat} (hc : c < y.w) (h : LoSt rt S σ0 m0 Q y k σ q1 q2 c st)
    (cont : ∀ st', Pt rt S σ0 m0 Q σ [(q2, 192 * y.w), (q1, 192 * y.w)] 8 (ws1 m0 Q y q1) st'.data → st'.pc = Host.addrOf (k + 179) →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) → Rows y q1 st'.data.dmem y.w → Vs st'.data.dmem q2 (c + 1) (loF y) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have P := h.P
  have h4 := X.I.h4
  have hq1 : (q1, 192 * y.w) ∈ [(q2, 192 * y.w), (q1, 192 * y.w)] := by simp
  have hq2 : (q2, 192 * y.w) ∈ [(q2, 192 * y.w), (q1, 192 * y.w)] := by simp
  have nw1 : NoWrap q1 (192 * y.w) := P.run.nw hq1
  have nw2 : NoWrap q2 (192 * y.w) := P.run.nw hq2
  have ap := P.run.apart rfl (List.mem_singleton_self _)
  refine P.to (sp' := 0) (ws' := ws1 m0 Q y q1) X.E X.hp h.pc c135 free_mem (by decide) (fun _ _ ↦ no_bad) (by simp [fnRg]) (by decide) (ok1 (by decide)) (fun _ h ↦ h) fun s1 env ev P1 D1 hs1 g1 m1 ↦ ?_
  have w48 : fw m0 s1.data 48 = off q1 (192 * c) := (m1 (48, rowS) (by simp)).trans (row_addr P ev h.r14)
  have w64 : fw m0 s1.data 64 = argA m0 := (m1 (64, .reg .r12) (by simp)).trans ((ev.reg .r12).trans h.r12)
  have w72 : fw m0 s1.data 72 = fB m0 + 48#64 := (m1 (72, .ptr 0 48) (by simp)).trans (ev.ptr 48)
  have w80 : fw m0 s1.data 80 = (Kraken.label! messageSmallAVtableLabel).toBitVec := m1 (80, .label messageSmallAVtableLabel) (by simp)
  have b1 : ∀ a, InRegions [(q2, 192 * y.w), (q1, 192 * y.w)] a → s1.data.dmem.get? a = st.data.dmem.get? a := fun a ha ↦ blk_did X.E P.run D1 (by decide) ha id
  have r1 : Rows y q1 s1.data.dmem y.w := fun c' hc' ↦ scs_same nw1 hc' (fun a ha ↦ b1 a ⟨_, hq1, ha⟩) (h.rows c' hc')
  have hh : y.half ≤ 8 := by omega
  refine row_call X.hf X.E X.hS P1 (hs1.1.trans (fnL_pc X.hf)) ((g1 (.rdi, .ptr 0 248) (by simp [fnRg])).trans (ev.ptr 248)) ((g1 (.rsi, .reg .r15) (by simp [fnRg])).trans ((ev.reg .r15).trans h.r15)) w64 w72 w80
    X.oH X.I.vH X.I.vA.1 X.I.vA.2 h4 (lo_clo X.ha (X.ha.label (j := 0) rfl) (P1.yGood X.E X.hS) rfl (P1.yFr X.E X.hS (o := 48) (by decide) (by decide) (by decide)) (P1.ySt X.E X.hS X.oH)
      (P1.wAt X.E (o := 48) (o' := 0) w48 (by decide)) h4 hh (P1.rowAt X hq1 hc r1)) (ok1 (by decide)) (fun _ h ↦ h) fun s2 P2 pc2 g2 b2 v2 ↦ ?_
  have gg : ∀ r, calleeSaved r = true → s2.data.regs.get64 r = st.data.regs.get64 r := fun r hr ↦ (g2 r hr).trans (D1.regs r (by cases r <;> first | exact absurd hr (by decide) | simp))
  refine store_step X P2 (pc2.trans hs1.2) c147 hq2 h.al hc ((gg .r13 rfl).trans h.r13) ((gg .r14 rfl).trans h.r14) v2 fun s3 P3 pc3 g3 v3 b3 ↦ ?_
  have bb : ∀ a, InRegions [(q2, 192 * y.w), (q1, 192 * y.w)] a → ¬ InRange (off q2 (192 * c)) 192 a → s3.data.dmem.get? a = st.data.dmem.get? a := fun a ha hn ↦ (b3 a ha hn).trans ((b2 a ha).trans (b1 a ha))
  exact cont s3 P3 pc3 (fun r hr ↦ (g3 r).trans (gg r hr))
    (fun c' hc' ↦ scs_same nw1 hc' (fun a ha ↦ bb a ⟨_, hq1, ha⟩ fun hn ↦ not_both ap nw2 nw1 (in_part nw2 hc hn) ha) (h.rows c' hc'))
    (vecs_next nw2 hc (fun a ha hn ↦ bb a ⟨_, hq2, ha⟩ hn) h.lo v3)

/-- **The loop over the lower rows**, to the call for the third block. -/
theorem lo_loop (X : Ctx rt S Sr σ0 m0 Q y k kf ka kb kc) (cont : ∀ st', Pt rt S σ0 m0 Q σ [(q2, 192 * y.w), (q1, 192 * y.w)] 0 (ws1 m0 Q y q1) st'.data → st'.pc = Kraken.label! "posix_memalign" →
    retOf st'.data = Host.addrOf (k + 188) → reg st'.data .rdi = fB m0 + 248#64 → reg st'.data .rsi = 64#64 → reg st'.data .rdx = BitVec.ofNat 64 (192 * y.w) → reg st'.data .rbx = Q →
      reg st'.data .r12 = argA m0 → reg st'.data .r13 = q2 → Rows y q1 st'.data.dmem y.w → Vs st'.data.dmem q2 y.w (loF y) → Eventually (step1 Host.exe) R st') :
    ∀ q c st, c + q + 1 = y.w → LoSt rt S σ0 m0 Q y k σ q1 q2 c st → Eventually (step1 Host.exe) R st := by
  have h0 := X.w0
  have hw := X.I.wLt
  have hq1 : (q1, 192 * y.w) ∈ [(q2, 192 * y.w), (q1, 192 * y.w)] := by simp
  have hq2 : (q2, 192 * y.w) ∈ [(q2, 192 * y.w), (q1, 192 * y.w)] := by simp
  intro q
  induction q with
  | zero =>
    intro c st hq h
    refine lo_body X (by omega) h fun s1 P pc g rows lo ↦ ?_
    refine P.to (sp' := 0) (ws' := ws1 m0 Q y q1) X.E X.hp pc c179' (by simp [runtimeSyms]) (by decide) (fun env ev ↦ bad1 ?_) (by simp) (by decide) (ok1 (by decide)) (fun _ h ↦ h) fun s2 env ev P2 D hs h1 _ ↦ ?_
    · rw [moreB_ev ((ev.reg .rbp).trans ((g .rbp rfl).trans h.rbp)) (by omega) (by omega)]
      simp; omega
    · refine cont s2 P2 hs.1 hs.2 ((h1 (.rdi, .ptr 0 248) (by simp)).trans (ev.ptr 248)) (h1 (.rsi, .lit 64) (by simp)) ((h1 (.rdx, .load 0 88 8) (by simp)).trans ((ev.load 88 (by decide)).trans (P.wds _ in88)))
        ((D.regs .rbx (by simp)).trans ((g .rbx rfl).trans h.rbx)) ((D.regs .r12 (by simp)).trans ((g .r12 rfl).trans h.r12)) ((D.regs .r13 (by simp)).trans ((g .r13 rfl).trans h.r13))
        (fun c' hc' ↦ scs_same (P.run.nw hq1) hc' (fun a ha ↦ blk_did X.E P.run D (by decide) ⟨_, hq1, ha⟩ id) (rows c' hc')) ?_
      have lo' := vecs_same (P.run.nw hq2) (by omega) (fun a ha ↦ blk_did X.E P.run D (by decide) ⟨_, hq2, ha⟩ id) lo
      rwa [show c + 1 = y.w by omega] at lo'
  | succ q ih =>
    intro c st hq h
    refine lo_body X (by omega) h fun s1 P pc g rows lo ↦ ?_
    refine P.to (sp' := 8) (ws' := ws1 m0 Q y q1) X.E X.hp pc c179 (by simp [runtimeSyms]) (by decide) (fun env ev ↦ bad1 ?_) (by simp) (by decide) (ok1 (by decide)) (fun _ h ↦ h) fun s2 env ev P2 D hs h1 _ ↦ ?_
    · rw [moreB_ev ((ev.reg .rbp).trans ((g .rbp rfl).trans h.rbp)) (by omega) (by omega)]
      simp; omega
    · refine ih (c + 1) s2 (by omega) ⟨P2, hs, h.al, (D.regs .rbx (by simp)).trans ((g .rbx rfl).trans h.rbx), (D.regs .r12 (by simp)).trans ((g .r12 rfl).trans h.r12), (D.regs .r13 (by simp)).trans ((g .r13 rfl).trans h.r13),
        (D.regs .r15 (by simp)).trans ((g .r15 rfl).trans h.r15), (h1 (.rbp, decS .rbp) (by simp)).trans ((decS_ev ((ev.reg .rbp).trans ((g .rbp rfl).trans h.rbp)) (by omega)).trans ?_),
        (h1 (.r14, incS .r14) (by simp)).trans ((incS_ev ((ev.reg .r14).trans ((g .r14 rfl).trans h.r14))).trans ?_),
        fun c' hc' ↦ scs_same (P.run.nw hq1) hc' (fun a ha ↦ blk_did X.E P.run D (by decide) ⟨_, hq1, ha⟩ id) (rows c' hc'),
        vecs_same (P.run.nw hq2) (by omega) (fun a ha ↦ blk_did X.E P.run D (by decide) ⟨_, hq2, ha⟩ id) lo⟩
      · exact congrArg (BitVec.ofNat 64) (by omega)
      · exact congrArg (BitVec.ofNat 64) (by omega)

/-- **At the head of the loop over the upper rows**, `c` vectors stored. -/
structure HiSt (rt : Runtime) (S : Nat) (σ0 : RtState) (m0 : MachineData) (Q : BitVec 64) (y : Dt) (k : Nat) (σ : RtState) (q1 q2 q3 : BitVec 64) (c : Nat) (st : MachineState) : Prop where
  P : Pt rt S σ0 m0 Q σ [(q3, 192 * y.w), (q2, 192 * y.w), (q1, 192 * y.w)] 8 (ws1 m0 Q y q1) st.data
  pc : st.pc = Host.addrOf (k + 201)
  al : q3.toNat % 64 = 0
  rbx : reg st.data .rbx = Q
  r12 : reg st.data .r12 = argA m0
  r13 : reg st.data .r13 = q2
  rbp : reg st.data .rbp = q3
  r15 : reg st.data .r15 = BitVec.ofNat 64 (y.w - c)
  r14 : reg st.data .r14 = BitVec.ofNat 64 (192 * c)
  rows : Rows y q1 st.data.dmem y.w
  lo : Vs st.data.dmem q2 y.w (loF y)
  hi : Vs st.data.dmem q3 c (hiF y)

/-- **One vector of upper rows.** -/
theorem hi_body (X : Ctx rt S Sr σ0 m0 Q y k kf ka kb kc) {c : Nat} (hc : c < y.w) (h : HiSt rt S σ0 m0 Q y k σ q1 q2 q3 c st)
    (cont : ∀ st', Pt rt S σ0 m0 Q σ [(q3, 192 * y.w), (q2, 192 * y.w), (q1, 192 * y.w)] 8 (ws1 m0 Q y q1) st'.data → st'.pc = Host.addrOf (k + 246) →
      (∀ r, calleeSaved r = true → st'.data.regs.get64 r = st.data.regs.get64 r) → Rows y q1 st'.data.dmem y.w → Vs st'.data.dmem q2 y.w (loF y) → Vs st'.data.dmem q3 (c + 1) (hiF y) →
        Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have P := h.P
  have h4 := X.I.h4
  have hq1 : (q1, 192 * y.w) ∈ [(q3, 192 * y.w), (q2, 192 * y.w), (q1, 192 * y.w)] := by simp
  have hq2 : (q2, 192 * y.w) ∈ [(q3, 192 * y.w), (q2, 192 * y.w), (q1, 192 * y.w)] := by simp
  have hq3 : (q3, 192 * y.w) ∈ [(q3, 192 * y.w), (q2, 192 * y.w), (q1, 192 * y.w)] := by simp
  have nw1 : NoWrap q1 (192 * y.w) := P.run.nw hq1
  have nw2 : NoWrap q2 (192 * y.w) := P.run.nw hq2
  have nw3 : NoWrap q3 (192 * y.w) := P.run.nw hq3
  have ap1 := P.run.apart (b' := (q1, 192 * y.w)) rfl (by simp)
  have ap2 := P.run.apart (b' := (q2, 192 * y.w)) rfl (by simp)
  refine P.to (sp' := 0) (ws' := ws1 m0 Q y q1) X.E X.hp h.pc c201 free_mem (by decide) (fun _ _ ↦ no_bad) (by simp [fnRg]) (by decide) (ok1 (by decide)) (fun _ h ↦ h) fun s1 env ev P1 D1 hs1 g1 m1 ↦ ?_
  have w48 : fw m0 s1.data 48 = off q1 (192 * c) := (m1 (48, rowS) (by simp)).trans (row_addr P ev h.r14)
  have w56 : fw m0 s1.data 56 = argA m0 := (m1 (56, .reg .r12) (by simp)).trans ((ev.reg .r12).trans h.r12)
  have w64 : fw m0 s1.data 64 = argA m0 := (m1 (64, .reg .r12) (by simp)).trans ((ev.reg .r12).trans h.r12)
  have w72 : fw m0 s1.data 72 = fB m0 + 48#64 := (m1 (72, .ptr 0 48) (by simp)).trans (ev.ptr 48)
  have w80 : fw m0 s1.data 80 = (Kraken.label! messageSmallBVtableLabel).toBitVec := m1 (80, .label messageSmallBVtableLabel) (by simp)
  have b1 : ∀ a, InRegions [(q3, 192 * y.w), (q2, 192 * y.w), (q1, 192 * y.w)] a → s1.data.dmem.get? a = st.data.dmem.get? a := fun a ha ↦ blk_did X.E P.run D1 (by decide) ha id
  have r1 : Rows y q1 s1.data.dmem y.w := fun c' hc' ↦ scs_same nw1 hc' (fun a ha ↦ b1 a ⟨_, hq1, ha⟩) (h.rows c' hc')
  refine row_call X.hf X.E X.hS P1 (hs1.1.trans (fnL_pc X.hf)) ((g1 (.rdi, .ptr 0 248) (by simp [fnRg])).trans (ev.ptr 248)) ((g1 (.rsi, .ptr 0 64) (by simp [fnRg])).trans (ev.ptr 64)) w64 w72 w80
    X.oH X.I.vH X.I.vB.1 X.I.vB.2 h4 (hi_clo X.hb (X.hb.label (j := 0) rfl) (P1.yGood X.E X.hS) rfl (P1.yFr X.E X.hS (o := 48) (by decide) (by decide) (by decide)) (P1.ySt X.E X.hS X.oH)
      (P1.wAt X.E (o := 48) (o' := 0) w48 (by decide)) (P1.wAt X.E (o := 48) (o' := 8) w56 (by decide)) (P1.run.statW X.oH (by decide) X.I.vH) h4 (P1.rowAt X hq1 hc r1)) (ok1 (by decide)) (fun _ h ↦ h)
    fun s2 P2 pc2 g2 b2 v2 ↦ ?_
  have gg : ∀ r, calleeSaved r = true → s2.data.regs.get64 r = st.data.regs.get64 r := fun r hr ↦ (g2 r hr).trans (D1.regs r (by cases r <;> first | exact absurd hr (by decide) | simp))
  refine store_step X P2 (pc2.trans hs1.2) c214 hq3 h.al hc ((gg .rbp rfl).trans h.rbp) ((gg .r14 rfl).trans h.r14) v2 fun s3 P3 pc3 g3 v3 b3 ↦ ?_
  have bb : ∀ a, InRegions [(q3, 192 * y.w), (q2, 192 * y.w), (q1, 192 * y.w)] a → ¬ InRange (off q3 (192 * c)) 192 a → s3.data.dmem.get? a = st.data.dmem.get? a := fun a ha hn ↦
    (b3 a ha hn).trans ((b2 a ha).trans (b1 a ha))
  exact cont s3 P3 pc3 (fun r hr ↦ (g3 r).trans (gg r hr))
    (fun c' hc' ↦ scs_same nw1 hc' (fun a ha ↦ bb a ⟨_, hq1, ha⟩ fun hn ↦ not_both ap1 nw3 nw1 (in_part nw3 hc hn) ha) (h.rows c' hc'))
    (vecs_same nw2 (Nat.le_refl _) (fun a ha ↦ bb a ⟨_, hq2, ha⟩ fun hn ↦ not_both ap2 nw3 nw2 (in_part nw3 hc hn) ha) h.lo)
    (vecs_next nw3 hc (fun a ha hn ↦ bb a ⟨_, hq3, ha⟩ hn) h.hi v3)

/-- **The loop over the upper rows.** -/
theorem hi_loop (X : Ctx rt S Sr σ0 m0 Q y k kf ka kb kc) (cont : ∀ st', Pt rt S σ0 m0 Q σ [(q3, 192 * y.w), (q2, 192 * y.w), (q1, 192 * y.w)] 8 (ws1 m0 Q y q1) st'.data → st'.pc = Host.addrOf (k + 249) →
    reg st'.data .rbx = Q → reg st'.data .r13 = q2 → reg st'.data .rbp = q3 → Vs st'.data.dmem q2 y.w (loF y) → Vs st'.data.dmem q3 y.w (hiF y) → Eventually (step1 Host.exe) R st') :
    ∀ q c st, c + q + 1 = y.w → HiSt rt S σ0 m0 Q y k σ q1 q2 q3 c st → Eventually (step1 Host.exe) R st := by
  have h0 := X.w0
  have hw := X.I.wLt
  have hq1 : (q1, 192 * y.w) ∈ [(q3, 192 * y.w), (q2, 192 * y.w), (q1, 192 * y.w)] := by simp
  have hq2 : (q2, 192 * y.w) ∈ [(q3, 192 * y.w), (q2, 192 * y.w), (q1, 192 * y.w)] := by simp
  have hq3 : (q3, 192 * y.w) ∈ [(q3, 192 * y.w), (q2, 192 * y.w), (q1, 192 * y.w)] := by simp
  intro q
  induction q with
  | zero =>
    intro c st hq h
    refine hi_body X (by omega) h fun s1 P pc g rows lo hi ↦ ?_
    refine P.to (sp' := 8) (ws' := ws1 m0 Q y q1) X.E X.hp pc c246' (by simp [runtimeSyms]) (by decide) (fun env ev ↦ bad1 ?_) (by simp) (by decide) (ok1 (by decide)) (fun _ h ↦ h) fun s2 env ev P2 D hs h1 _ ↦ ?_
    · rw [moreB_ev ((ev.reg .r15).trans ((g .r15 rfl).trans h.r15)) (by omega) (by omega)]
      simp; omega
    · refine cont s2 P2 hs ((D.regs .rbx (by simp)).trans ((g .rbx rfl).trans h.rbx)) ((D.regs .r13 (by simp)).trans ((g .r13 rfl).trans h.r13)) ((D.regs .rbp (by simp)).trans ((g .rbp rfl).trans h.rbp))
        (vecs_same (P.run.nw hq2) (Nat.le_refl _) (fun a ha ↦ blk_did X.E P.run D (by decide) ⟨_, hq2, ha⟩ id) lo) ?_
      have hi' := vecs_same (P.run.nw hq3) (by omega) (fun a ha ↦ blk_did X.E P.run D (by decide) ⟨_, hq3, ha⟩ id) hi
      rwa [show c + 1 = y.w by omega] at hi'
  | succ q ih =>
    intro c st hq h
    refine hi_body X (by omega) h fun s1 P pc g rows lo hi ↦ ?_
    refine P.to (sp' := 8) (ws' := ws1 m0 Q y q1) X.E X.hp pc c246 (by simp [runtimeSyms]) (by decide) (fun env ev ↦ bad1 ?_) (by simp) (by decide) (ok1 (by decide)) (fun _ h ↦ h) fun s2 env ev P2 D hs h1 _ ↦ ?_
    · rw [moreB_ev ((ev.reg .r15).trans ((g .r15 rfl).trans h.r15)) (by omega) (by omega)]
      simp; omega
    · refine ih (c + 1) s2 (by omega) ⟨P2, hs, h.al, (D.regs .rbx (by simp)).trans ((g .rbx rfl).trans h.rbx), (D.regs .r12 (by simp)).trans ((g .r12 rfl).trans h.r12), (D.regs .r13 (by simp)).trans ((g .r13 rfl).trans h.r13),
        (D.regs .rbp (by simp)).trans ((g .rbp rfl).trans h.rbp), (h1 (.r15, decS .r15) (by simp)).trans ((decS_ev ((ev.reg .r15).trans ((g .r15 rfl).trans h.r15)) (by omega)).trans ?_),
        (h1 (.r14, incS .r14) (by simp)).trans ((incS_ev ((ev.reg .r14).trans ((g .r14 rfl).trans h.r14))).trans ?_),
        fun c' hc' ↦ scs_same (P.run.nw hq1) hc' (fun a ha ↦ blk_did X.E P.run D (by decide) ⟨_, hq1, ha⟩ id) (rows c' hc'),
        vecs_same (P.run.nw hq2) (Nat.le_refl _) (fun a ha ↦ blk_did X.E P.run D (by decide) ⟨_, hq2, ha⟩ id) lo,
        vecs_same (P.run.nw hq3) (by omega) (fun a ha ↦ blk_did X.E P.run D (by decide) ⟨_, hq3, ha⟩ id) hi⟩
      · exact congrArg (BitVec.ofNat 64) (by omega)
      · exact congrArg (BitVec.ofNat 64) (by omega)

/-- The second block and its vectors, to the call for the third one. -/
theorem st_second (X : Ctx rt S Sr σ0 m0 Q y k kf ka kb kc) (hR : ∀ st, AllocStop st → R st) (P1 : Pt rt S σ0 m0 Q σ [(q1, 192 * y.w)] 0 (ws1 m0 Q y q1) st.data)
    (pc1 : st.pc = Kraken.label! "posix_memalign") (ret1 : retOf st.data = Host.addrOf (k + 113)) (di1 : reg st.data .rdi = fB m0 + 248#64) (si1 : reg st.data .rsi = 64#64)
    (dx1 : reg st.data .rdx = BitVec.ofNat 64 (192 * y.w)) (rows1 : Rows y q1 st.data.dmem y.w)
    (cont : ∀ σ' q2 st', Pt rt S σ0 m0 Q σ' [(q2, 192 * y.w), (q1, 192 * y.w)] 0 (ws1 m0 Q y q1) st'.data → st'.pc = Kraken.label! "posix_memalign" → q2.toNat % 64 = 0 →
      retOf st'.data = Host.addrOf (k + 188) → reg st'.data .rdi = fB m0 + 248#64 → reg st'.data .rsi = 64#64 → reg st'.data .rdx = BitVec.ofNat 64 (192 * y.w) → reg st'.data .rbx = Q →
        reg st'.data .r12 = argA m0 → reg st'.data .r13 = q2 → Rows y q1 st'.data.dmem y.w → Vs st'.data.dmem q2 y.w (loF y) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have h0 := X.w0
  refine st_align X P1 pc1 ret1 di1 si1 dx1 c113 c113' (fun σ2 s2 P2 pc2 z2 why ↦ ?_) fun σ2 s2 q2 P2 pc2 b2 n2 a2 _ k2 ↦ ?_
  · refine P2.to (sp' := 8) (ws' := []) X.E X.hp pc2 c126' free_mem (by decide) (fun env ev ↦ bad1 ?_) (by simp) (by decide) rfl (fun _ h ↦ by cases h) fun s3 _ _ P3 _ hs _ _ ↦ err_run X hR P3 hs c1055 (by decide) (by decide) why
    rw [isZ_ev, show (Sym.reg Reg64.r13).eval env = _ from (ev.reg .r13).trans z2]; rfl
  have h1 : (q1, 192 * y.w) ∈ [(q2, 192 * y.w), (q1, 192 * y.w)] := by simp
  refine P2.to (sp' := 8) (ws' := ws1 m0 Q y q1) X.E X.hp pc2 c126 free_mem (by decide) (fun env ev ↦ bad1 ?_) (by simp) (by decide) (ok1 (by decide)) (fun _ h ↦ h) fun s3 env ev P3 D3 hs3 g3 _ ↦ ?_
  · rw [isZ_ev, show (Sym.reg Reg64.r13).eval env = _ from (ev.reg .r13).trans b2]
    simpa using n2
  have L : LoSt rt S σ0 m0 Q y k σ2 q1 q2 0 s3 :=
    { P := P3, pc := hs3, al := a2
      rbx := (g3 (.rbx, .load 0 152 8) (by simp)).trans ((ev.load 152 (by decide)).trans (P2.wds (152, Q) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
      r12 := (g3 (.r12, .ptr 0 1448) (by simp)).trans ((ev.ptr 1448).trans (argA_eq m0))
      r13 := (D3.regs .r13 (by simp)).trans b2
      r15 := (g3 (.r15, .ptr 0 64) (by simp)).trans (ev.ptr 64)
      rbp := (g3 (.rbp, .load 0 120 8) (by simp)).trans ((ev.load 120 (by decide)).trans (P2.wds (120, _) (List.mem_cons_of_mem _ List.mem_cons_self)))
      r14 := g3 (.r14, .lit 0) (by simp)
      rows := fun c hc ↦ scs_same (P2.run.nw h1) hc (fun a ha ↦ (blk_did X.E P2.run D3 (by decide) ⟨_, h1, ha⟩ id).trans (k2 a ⟨_, List.mem_singleton_self _, ha⟩)) (rows1 c hc)
      lo := fun _ h ↦ absurd h (Nat.not_lt_zero _) }
  exact lo_loop X (fun s4 P4 pc4 ↦ cont σ2 q2 s4 P4 pc4 a2) (y.w - 1) 0 s3 (by omega) L

/-- The third block and its vectors. -/
theorem st_third (X : Ctx rt S Sr σ0 m0 Q y k kf ka kb kc) (hR : ∀ st, AllocStop st → R st) (P4 : Pt rt S σ0 m0 Q σ [(q2, 192 * y.w), (q1, 192 * y.w)] 0 (ws1 m0 Q y q1) st.data)
    (pc4 : st.pc = Kraken.label! "posix_memalign") (ret4 : retOf st.data = Host.addrOf (k + 188)) (di4 : reg st.data .rdi = fB m0 + 248#64) (si4 : reg st.data .rsi = 64#64)
    (dx4 : reg st.data .rdx = BitVec.ofNat 64 (192 * y.w)) (rbx4 : reg st.data .rbx = Q) (r124 : reg st.data .r12 = argA m0) (r134 : reg st.data .r13 = q2) (rows4 : Rows y q1 st.data.dmem y.w)
    (lo4 : Vs st.data.dmem q2 y.w (loF y))
    (cont : ∀ σ' q3 st', Pt rt S σ0 m0 Q σ' [(q3, 192 * y.w), (q2, 192 * y.w), (q1, 192 * y.w)] 8 (ws1 m0 Q y q1) st'.data → st'.pc = Host.addrOf (k + 249) → q3.toNat % 64 = 0 → reg st'.data .rbx = Q →
      reg st'.data .r13 = q2 → reg st'.data .rbp = q3 → Vs st'.data.dmem q2 y.w (loF y) → Vs st'.data.dmem q3 y.w (hiF y) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have h0 := X.w0
  have h1 : (q1, 192 * y.w) ∈ [(q2, 192 * y.w), (q1, 192 * y.w)] := by simp
  have h2 : (q2, 192 * y.w) ∈ [(q2, 192 * y.w), (q1, 192 * y.w)] := by simp
  refine st_align X P4 pc4 ret4 di4 si4 dx4 c188 c188' (fun σ5 s5 P5 pc5 z5 why ↦ ?_) fun σ5 s5 q3 P5 pc5 b5 n5 a5 g5 k5 ↦ ?_
  · refine P5.to (sp' := 8) (ws' := []) X.E X.hp pc5 c195' free_mem (by decide) (fun env ev ↦ bad1 ?_) (by simp) (by decide) rfl (fun _ h ↦ by cases h) fun s6 _ _ P6 _ hs _ _ ↦ err_run X hR P6 hs c1060 (by decide) (by decide) why
    rw [isZ_ev, show (Sym.reg Reg64.rbp).eval env = _ from (ev.reg .rbp).trans z5]; rfl
  have k1 : (q1, 192 * y.w) ∈ [(q3, 192 * y.w), (q2, 192 * y.w), (q1, 192 * y.w)] := by simp
  have k2' : (q2, 192 * y.w) ∈ [(q3, 192 * y.w), (q2, 192 * y.w), (q1, 192 * y.w)] := by simp
  refine P5.to (sp' := 8) (ws' := ws1 m0 Q y q1) X.E X.hp pc5 c195 free_mem (by decide) (fun env ev ↦ bad1 ?_) (by simp) (by decide) (ok1 (by decide)) (fun _ h ↦ h) fun s6 env ev P6 D6 hs6 g6 _ ↦ ?_
  · rw [isZ_ev, show (Sym.reg Reg64.rbp).eval env = _ from (ev.reg .rbp).trans b5]
    simpa using n5
  have L : HiSt rt S σ0 m0 Q y k σ5 q1 q2 q3 0 s6 :=
    { P := P6, pc := hs6, al := a5
      rbx := (D6.regs .rbx (by simp)).trans ((g5 .rbx rfl (by simp)).trans rbx4)
      r12 := (D6.regs .r12 (by simp)).trans ((g5 .r12 rfl (by simp)).trans r124)
      r13 := (D6.regs .r13 (by simp)).trans ((g5 .r13 rfl (by simp)).trans r134)
      rbp := (D6.regs .rbp (by simp)).trans b5
      r15 := (g6 (.r15, .load 0 120 8) (by simp)).trans ((ev.load 120 (by decide)).trans (P5.wds (120, _) (List.mem_cons_of_mem _ List.mem_cons_self)))
      r14 := g6 (.r14, .lit 0) (by simp)
      rows := fun c hc ↦ scs_same (P5.run.nw k1) hc (fun a ha ↦ (blk_did X.E P5.run D6 (by decide) ⟨_, k1, ha⟩ id).trans (k5 a ⟨_, h1, ha⟩)) (rows4 c hc)
      lo := vecs_same (P5.run.nw k2') (Nat.le_refl _) (fun a ha ↦ (blk_did X.E P5.run D6 (by decide) ⟨_, k2', ha⟩ id).trans (k5 a ⟨_, h2, ha⟩)) lo4
      hi := fun _ h ↦ absurd h (Nat.not_lt_zero _) }
  exact hi_loop X (fun s7 P7 pc7 ↦ cont σ5 q3 s7 P7 pc7 a5) (y.w - 1) 0 s6 (by omega) L

/-- **From the entry to the three blocks**, or to a refused allocation. -/
theorem st_blocks (X : Ctx rt S Sr σ0 m0 Q y k kf ka kb kc) (hR : ∀ st, AllocStop st → R st) (cont : ∀ σ q1 q2 q3 st', Pt rt S σ0 m0 Q σ [(q3, 192 * y.w), (q2, 192 * y.w), (q1, 192 * y.w)] 8 (ws1 m0 Q y q1) st'.data →
    st'.pc = Host.addrOf (k + 249) → q2.toNat % 64 = 0 → q3.toNat % 64 = 0 → reg st'.data .rbx = Q → reg st'.data .r13 = q2 → reg st'.data .rbp = q3 → Vs st'.data.dmem q2 y.w (loF y) →
      Vs st'.data.dmem q3 y.w (hiF y) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R ⟨m0, Host.addrOf (k + 0)⟩ :=
  st_copy X hR fun _ q1 _ P1 pc1 ret1 di1 si1 dx1 rows1 ↦ st_second X hR P1 pc1 ret1 di1 si1 dx1 rows1 fun _ q2 _ P4 pc4 a2 ret4 di4 si4 dx4 rbx4 r124 r134 rows4 lo4 ↦
    st_third X hR P4 pc4 ret4 di4 si4 dx4 rbx4 r124 r134 rows4 lo4 fun σ q3 s7 P7 pc7 a3 ↦ cont σ q1 q2 q3 s7 P7 pc7 a2 a3

end

end

end ProverAsm.Bus.X64.Table.Small
