module

public import ProverAsm.Whir.Rec.Commit.Sum58Walk
import ProverAsm.Whir.Open.Free
import ProverAsm.Bus.X64.LayoutTables.Pair.Frame
import ProverAsm.Runtime.Fragment

/-!
# The out-of-domain value's sum: from the empty slots to the slots' sum (directives 2935 to 3074, x86-64)

- `SumWords.keep`: a stretch that writes other bytes keeps the job's words and rows.
- `sum_end`: what the two ways of the job leave, with `IN_TASK` clear again.
- `slots_run`: the slots hold values that add up to the sum over all chunks.
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Statement.Whir.X64
open ProverAsm.Whir.Open (FrLow itAt Lead one_eq)
open ProverAsm.Statement.Whir (proverStateBytes)
open ProverAsm.Whir.X64.RecDrain (OptEAt tabA)
open LeanVM.Parameters

set_option linter.unusedSectionVars false

@[expose] public section

/-- The ranges of the frame that the sum's code and the dispatch write. -/
abbrev lim58J : List (Nat × Nat) := [(960, 976), (3136, 3160), (40, 44), (224, 232)]

end

public section

section
variable [Host] {rt : Runtime} {S Sd Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 m1 : MachineData} {d1 : DataMem} {own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {k kt : Nat} {buf pp ep : BitVec 64} {p eq : List E} {s0 st : MachineState} {L : List (Nat × Nat)}

local notation "taken" => a.owned ++ a.psBufs.blocks

theorem es_length : ∀ xs : List E, (xs.flatMap E.toBytes).length = 24 * xs.length
  | [] => rfl
  | x :: xs => by rw [List.flatMap_cons, List.length_append, es_length xs, NativeProver.Transcript.length_toBytes, List.length_cons, Nat.mul_succ]; exact Nat.add_comm _ _

theorem SumWords.keep {m m' : MachineData} (h : SumWords m0 T buf pp ep p eq m) {L : List (Nat × Nat)} (hf : FrSame m0 recFrame frN L m.dmem m'.dmem)
    (hL : ([960, 968, 3136, 3144, 3152, 1504, 400, 408, 504, 512, 2112, 2120].all fun o ↦ clear L o) = true) (h1 : ∀ x, InRange pp (24 * p.length) x → m'.dmem.get? x = m.dmem.get? x)
    (h2 : ∀ x, InRange ep (24 * eq.length) x → m'.dmem.get? x = m.dmem.get? x) : SumWords m0 T buf pp ep p eq m' := by
  simp only [List.all_cons, List.all_nil, Bool.and_eq_true, and_true] at hL
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12⟩ := hL
  have es : ∀ {q : BitVec 64} {xs : List E}, ProverAsm.Statement.Whir.EsAt m.dmem q xs → (∀ x, InRange q (24 * xs.length) x → m'.dmem.get? x = m.dmem.get? x) → ProverAsm.Statement.Whir.EsAt m'.dmem q xs := fun {q xs} he hk ↦
    ⟨he.1, fun i hi ↦ (hk _ (inRange_lt' (by rwa [es_length] at hi))).trans (he.2 i hi)⟩
  exact ⟨hf.frWord h.w960 c1 (by decide), hf.frWord h.w968 c2 (by decide), hf.frWord h.w3136 c3 (by decide), hf.frWord h.w3144 c4 (by decide), hf.frWord h.w3152 c5 (by decide), hf.frWord h.w1504 c6 (by decide),
    hf.frWord h.w400 c7 (by decide), hf.frWord h.w408 c8 (by decide), hf.frWord h.w504 c9 (by decide), hf.frWord h.w512 c10 (by decide), hf.frWord h.w2112 c11 (by decide), hf.frWord h.w2120 c12 (by decide), es h.rows h1, es h.eqs h2⟩

/-- A held byte is not in the frame, and is not `IN_TASK`. -/
theorem own_off (H : Home rt S σ T pool wp tb cell sc taken a.ps m0) (h : CallKept rt S σ T pool wp tb cell sc recFrame taken a.ps m0 σ' lines' own m1) {F' : Nat} (hF : F' ≤ S) {q : BitVec 64} (hq : InRegions own q) : ¬ (FrLow m0 F' q ∨ q = itAt tb) := by
  obtain ⟨b, hb, hq⟩ := hq
  rintro (hx | rfl)
  · exact h.own_stk H hb hq (H.stkR.mpr (by unfold FrLow at hx; omega))
  · exact (h.own_src hb hq).elim H.task_rt fun ⟨b', hb', hx⟩ ↦ H.task_blocks ⟨b', List.mem_cons_of_mem _ hb', hx⟩

/-- **The job is done and `IN_TASK` is clear** (directives 3072 to 3074): what the two ways of the job leave. -/
theorem sum_end (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hS : recFrame + 8 ≤ S) (hp : Placed recCode k)
    (hM : Mid rt S σ T pool wp tb cell sc taken a.ps m0 d1 own recFrame σ' lines' ((buf, 128 * T) :: own) L m1) (hnew : (buf, 128 * T) ∉ own) {F' : Nat} (hF : F' ≤ S) {x : MachineData} (hL : Lead m0 F' tb m1 x)
    (hf : FrSame m0 recFrame frN (frOf lim58) m1.dmem x.dmem) (D : Left58 rt S σ T pool wp tb cell sc taken a.ps m0 ((buf, 128 * T) :: own) buf x st.data) (hsum : SlotsSum T buf p eq st.data.dmem)
    (rbp : reg st.data .rbp = itAt tb) (hpc : st.pc = Host.addrOf (k + 3072)) (hr : Reaches s0 st) {R : MachineState → Prop}
    (cont : ∀ st' σ2 l2, Mid rt S σ T pool wp tb cell sc taken a.ps m0 d1 own recFrame σ2 l2 ((buf, 128 * T) :: own) (L ++ lim58J) st'.data → SlotsSum T buf p eq st'.data.dmem → FrSame m0 recFrame frN lim58J m1.dmem st'.data.dmem →
      reg st'.data .r14 = reg st.data .r14 → reg st'.data .r15 = reg st.data .r15 → st'.pc = Host.addrOf (k + 3074) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have h := hM.kept
  obtain ⟨J, En, Hl, D⟩ := D
  have hr1 := H.rsp
  have hrf : recFrame = 7816 := rfl
  have hmap : (st.data.dmem.get? (itAt tb)).isSome := D.map _ (hL.kept _ (by have := h.inTask.1 0 (by decide); rwa [show itAt tb + BitVec.ofNat 64 0 = itAt tb from BitVec.add_zero _] at this)) H.task_rt
    fun ⟨b, hb, hx⟩ ↦ H.task_blocks ⟨b, List.mem_cons_of_mem _ hb, hx⟩
  refine sum_tail hp rbp hmap hpc hr fun st' r1 r2 r3 r4 r5 r14 r15 hpc' hr' ↦ ?_
  obtain ⟨σ2, l2, hk⟩ := D.kept
  have hk := hk st'.data r1 (r2.trans D.df) r3 r4 r5
  -- No byte of the frame or of the arguments is `IN_TASK`.
  have hne : ∀ i < frN, slot m0 recFrame i ≠ itAt tb := fun i hi he ↦ by
    have hi : i < recFrame + 16 := hi
    have h4 := hAr.wrap
    have e2 : (slot m0 recFrame i).toNat = (rspOf m0).toNat - recFrame + i := by
      unfold slot
      rw [toNat_add_ofNat _ _ (by rw [H.sub (by omega)]; omega), H.sub (by omega)]
    by_cases hc : i < recFrame + 8
    · exact H.taskOff.1 (show scratchRet m0 S (itAt tb) from he ▸ H.stkR.mpr (by omega))
    · refine hAr.task (i - (recFrame + 8)) (by omega) (BitVec.eq_of_toNat_eq ?_ |>.trans he)
      have e1 : (off (rspOf m0) 8).toNat = (rspOf m0).toNat + 8 := toNat_add_ofNat _ _ (by omega)
      rw [e2]
      show (off (rspOf m0) 8 + BitVec.ofNat 64 _).toNat = _
      rw [toNat_add_ofNat _ _ (by rw [e1]; omega), e1]
      omega
  have hnt : ∀ {q}, InRange a.ps proverStateBytes q → q ≠ itAt tb := fun hq he ↦ by
    rw [he] at hq
    exact H.task_blocks ⟨_, List.mem_cons_self, hq⟩
  have f3 : FrSame m0 recFrame frN [] st.data.dmem st'.data.dmem := fun i hi _ ↦ r4 _ (hne i hi)
  have fr : FrSame m0 recFrame frN lim58J m1.dmem st'.data.dmem := ((hf.trans D.frame).trans f3).mono (by decide +kernel)
  have same : ∀ q, InRegions ((buf, 128 * T) :: own) q → ¬ InRange buf (128 * T) q → st'.data.dmem.get? q = m1.dmem.get? q := fun q hq hw ↦
    ((r4 q fun he ↦ own_off H h hF hq (.inr he)).trans (D.held q hq hw)).trans (hL.same q (own_off H h hF hq))
  refine cont st' σ2 l2 ⟨⟨hk, hM.frame.trans fr, hM.same.trans fun b hb q hq ↦ same q ⟨b, List.mem_cons_of_mem _ hb, hq⟩ fun hx ↦ hnew (ProverAsm.Whir.Open.own_eq h (List.mem_cons_of_mem _ hb) List.mem_cons_self hq hx ▸ hb), hM.sub⟩, fun q hq ↦ (((r4 q (hnt hq)).trans (D.state q hq)).trans (hL.same q fun hx ↦ hx.elim (fun hx ↦
    ps_stk H hq (H.stkR.mpr (by unfold FrLow at hx; omega))) (hnt hq))).trans (hM.state q hq)⟩ ?_ fr r14 r15 hpc' hr'
  obtain ⟨vs, v1, v2⟩ := hsum
  refine ⟨vs, fun w hw ↦ ProverX64V3Clmul.Whir.RecDrain.optE_keep (v1 w hw) fun q hq ↦ r4 q fun he ↦ own_off H h hF ⟨_, List.mem_cons_self, ?_⟩ (.inr he), v2⟩
  exact ProverX64V3Clmul.Whir.RecDrain.slot_sub (P := prm58 m0 T cell buf 0 0 [] []) hw hq

/-- **The sum over the chunks** (directives 2935 to 3074): the slots hold values that add up to it, on the pool's threads or by the body itself. The premises `h16` (the table that the job reads is aligned)
and `hhole` are on the image. -/
theorem slots_run (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (h16 : (tabA : BitVec 64).toNat % 16 = 0) (hhole : HoleOff rt) (hp : Placed recCode k)
    (hpt : Placed ProverX64V3Clmul.Whir.RecursiveProverWithPreparedBasisClosure2Closure1.code kt) (hplt : PltJmp "__tls_get_addr") (htls : TlsGetAddrSpec rt Sr tb) (hd : DrainSpecMachine rt Sd cell sc.off)
    (hbud : rt.budget + 112 ≤ Sd) (hSr : Sr + 112 ≤ Sd) (hS : Sd + drainFrame + 8 + recFrame ≤ S)
    (h : ZeroAt rt S σ T pool wp tb cell sc taken a.ps m0 d1 own σ' lines' buf T p.length L T st) (hnew : (buf, 128 * T) ∉ own) (hal : buf.toNat % 128 = 0) (w8 : FrWord m0 8 (itAt tb).toNat st.data)
    (hP : VecHeld own st.data.dmem (fr m0 496) p) (hQ : VecHeld own st.data.dmem (fr m0 2104) eq) (hle : p.length ≤ eq.length) (hp0 : 0 < p.length) (hsz : p.length < 2 ^ 56) (h0 : 0 < T)
    (hpc : st.pc = Host.addrOf (k + 2935)) (hr : Reaches s0 st) {R : MachineState → Prop}
    (cont : ∀ st' σ2 l2, Mid rt S σ T pool wp tb cell sc taken a.ps m0 d1 own recFrame σ2 l2 ((buf, 128 * T) :: own) (L ++ lim58J) st'.data → SlotsSum T buf p eq st'.data.dmem → FrSame m0 recFrame frN lim58J st.data.dmem st'.data.dmem →
      reg st'.data .r14 = BitVec.ofNat 64 (128 * T) → reg st'.data .r15 = BitVec.ofNat 64 T → st'.pc = Host.addrOf (k + 3074) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hT : T < 2 ^ 56 := hE.few.2.2
  have hrf : recFrame = 7816 := rfl
  have hdr : drainFrame = 128 := rfl
  have hS8 : recFrame + 8 ≤ S := by omega
  have hk := h.mid.kept
  have e8 : ∀ o, fr m0 o + 8#64 = fr m0 (o + 8) := fun o ↦ (ProverAsm.Whir.Rec.Kit.fr_off (m0 := m0) o 8).symm
  have e16 : ∀ o, fr m0 o + 16#64 = fr m0 (o + 16) := fun o ↦ (ProverAsm.Whir.Rec.Kit.fr_off (m0 := m0) o 16).symm
  obtain ⟨pp, ⟨⟨-, -, p1, p2, -⟩, p3⟩, hp1⟩ := hP
  obtain ⟨ep, ⟨⟨-, -, q1, q2, -⟩, q3⟩, hq1⟩ := hQ
  have p1 : FrWord m0 504 pp.toNat st.data := by
    unfold FrWord
    rw [← show fr m0 496 + _ = fr m0 504 from e8 496]
    exact ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt p1
  have p2 : FrWord m0 512 p.length st.data := by
    unfold FrWord
    rw [← show fr m0 496 + _ = fr m0 512 from e16 496]
    exact ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt p2
  have q1 : FrWord m0 2112 ep.toNat st.data := by
    unfold FrWord
    rw [← show fr m0 2104 + _ = fr m0 2112 from e8 2104]
    exact ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt q1
  have q2 : FrWord m0 2120 eq.length st.data := by
    unfold FrWord
    rw [← show fr m0 2104 + _ = fr m0 2120 from e16 2104]
    exact ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt q2
  have hto : ¬ InRange (addrOf topologyLabel) topoBytes (itAt tb) := fun hx ↦ (siteRo58 hE hI).off H (.inl (.inr (.inl hx)))
  refine store_start H hAr hS8 (size := p.length) hAr.task hto hp hk h.regs w8 hT hsz hpc hr fun s hL hf hg hpc' hr' ↦ ?_
  have inO : ∀ {q n x}, Held own q n → InRange q n x → InRegions ((buf, 128 * T) :: own) x := fun hq hx ↦ by
    rcases hq with rfl | ⟨b, hb, rfl, hn⟩
    · exact absurd hx (Nat.not_lt_zero _)
    · exact ⟨b, List.mem_cons_of_mem _ hb, Nat.lt_of_lt_of_le hx hn⟩
  have same : ∀ {x}, InRegions ((buf, 128 * T) :: own) x → s.data.dmem.get? x = st.data.dmem.get? x := fun hx ↦ hL.same _ (own_off H hk (by omega) hx)
  have es : ∀ {q : BitVec 64} {xs : List E}, ProverAsm.Statement.Bus.EsAt st.data.dmem q xs → Held own q (24 * xs.length) → ProverAsm.Statement.Whir.EsAt s.data.dmem q xs := fun {q xs} he hh ↦
    ⟨he.1, fun i hi ↦ (same (inO hh (inRange_lt' (by rwa [es_length] at hi)))).trans (he.2 i hi)⟩
  have kp : ∀ {o v}, FrWord m0 o v st.data → clear (frOf lim58) o = true → o + 8 ≤ frN → FrWord m0 o v s.data := fun hw hc ho ↦ hf.frWord hw hc ho
  have hw : SumWords m0 T buf pp ep p eq s.data := ⟨hg.w960, hg.w968, hg.w3136, hg.w3144, hg.w3152, kp h.regs.w1504 (by decide) (by decide), kp h.regs.w400 (by decide) (by decide), kp h.regs.w408 (by decide) (by decide),
    kp p1 (by decide) (by decide), kp p2 (by decide) (by decide), kp q1 (by decide) (by decide), kp q2 (by decide) (by decide), es p3 hp1, es q3 hq1⟩
  have bin : ∀ i < T, ∀ j < 8, InRegions ((buf, 128 * T) :: own) (off buf (128 * i) + BitVec.ofNat 64 j) := fun i hi j hj ↦ ⟨_, List.mem_cons_self, by
    unfold off
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_lt' (show 128 * i + j < 128 * T by omega)⟩
  have hz : ∀ i < T, WordAt s.data.dmem (off buf (128 * i)) 8 0 := fun i hi ↦ (h.done i hi).of_agree fun j hj ↦ same (bin i hi j hj)
  have rbx : (reg s.data .rbx).toNat = (p.length + 2048 - 1) / 2048 := by rw [hg.rbx, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have r14 : reg s.data .r14 = BitVec.ofNat 64 (128 * T) := hg.r14.trans h.regs.r14
  have r15 : reg s.data .r15 = BitVec.ofNat 64 T := hg.r15.trans h.regs.r15
  rcases hpc' with ⟨hpc', h2⟩ | hpc'
  · refine (eventually_reaches (sum_pool hE hI htb h16 hhole hp hpt hd hbud hS h2 hk hnew hL hal hw hp1 hq1 hle hp0 hz (kp w8 (by decide) (by decide)) rbx hpc')).bind fun e ⟨⟨e1, e2, e3, e4, D, e5⟩, hr2⟩ ↦ ?_
    exact sum_end hE hI htb hS8 hp h.mid hnew (by omega) hL hf D e5 e2 e1 (hr'.trans hr2) fun st' σ2 l2 x1 x2 x3 x4 x5 ↦ cont st' σ2 l2 x1 x2 x3 (x4.trans (e3.trans r14)) (x5.trans (e4.trans r15))
  · refine sum_call H hAr hS8 hp hk hL (n := (p.length + 2048 - 1) / 2048) (by omega) (by omega) hg.rbx hpc' hr' fun c l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 hr2 ↦ ?_
    have same2 : ∀ {x}, InRegions ((buf, 128 * T) :: own) x → c.data.dmem.get? x = s.data.dmem.get? x := fun hx ↦ l3 _ (own_off H hk (by omega) hx)
    have hwc := hw.keep l2 (by decide) (fun x hx ↦ same2 (inO hp1 hx)) fun x hx ↦ same2 (inO hq1 hx)
    refine (eventually_reaches (sum_lone hE hI htb h16 hpt hplt htls hSr hS h0 hk hnew l1 hal hwc hp1 hq1 hle hp0 (fun i hi ↦ (hz i hi).of_agree fun j hj ↦ same2 (bin i hi j hj)) l4 l1.df l5 l6 l7 l9)).bind
      fun e ⟨⟨e1, e2, D, e5⟩, hr3⟩ ↦ ?_
    exact sum_end hE hI htb hS8 hp h.mid hnew (by omega) l1 ((hf.trans l2).mono (by decide)) D e5 ((e2 .rbp rfl).trans ((l8 .rbp rfl (by decide)).trans hg.rbp)) (e1.trans l10) (hr2.trans hr3)
      fun st' σ2 l2 x1 x2 x3 x4 x5 ↦ cont st' σ2 l2 x1 x2 x3 (x4.trans ((e2 .r14 rfl).trans ((l8 .r14 rfl (by decide)).trans r14))) (x5.trans ((e2 .r15 rfl).trans ((l8 .r15 rfl (by decide)).trans r15)))

end

#guard_axioms slots_run

end

end ProverAsm.Whir.Rec.Commit
