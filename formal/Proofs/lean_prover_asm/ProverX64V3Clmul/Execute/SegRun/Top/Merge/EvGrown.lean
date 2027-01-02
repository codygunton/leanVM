module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fences
public import ProverX64V3Clmul.Runtime.FailStop
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvCallees
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvLinkPut

/-!
# The merge's events in `segments::run` (x86-64): a store past `used`

A store to a cell `k` past `used` calls `Mem::grow` (`3406`, `3432`, `3444`), then goes to the cell's page's slot
(`3120`, `3269`, `3334`): `EvM.growCall`, `EvM.growPage` once for the three sites, `growP_step`, `growB_step`,
`growA_step` each one's. The model's event is a store on the memory grown (`EvPutOf.grow`), and the store's word stays
in the frame.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverX64V3Clmul.Runtime (FailStop)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters (E)
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Event)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Execute.SegRun (pageCells)
open ProverX64V3Clmul.Execute.SegWalk (WordE)

public section

variable [Host] {F : EvFix} {l : List Event} {m mo : Mem GPow} {g : Nat → BitVec 64} {st : MachineState} {v : Event}
  {k : Nat} {w : E}

/-- A store past `used` is one on the memory grown. -/
theorem EvPutOf.grow (h : EvPutOf F v m m k w) (hu : m.used ≤ k) : EvPutOf F v m (m.grow k) k w :=
  fun s' gs w' gj a1 a2 ↦ (h s' gs w' gj a1 a2).trans (by rw [put_grow hu])

/-- A word of the frame off a call's result. -/
theorem FrameC.wordE {c : Ctx} {d d' : DataMem} (h : FrameC c d d') {o : Nat} (ho : o + 24 ≤ 1024)
    (hw : WordE d (c.R + BitVec.ofNat 64 o) w) : WordE d' (c.R + BitVec.ofNat 64 o) w :=
  wordE_agree hw fun x hx ↦ h o 24 (by omega) (.inl ho) x hx

/-- The `Mem`'s address in RDI or RSI at a call's leaf. -/
theorem mem_arg [ObPin] {i r : Nat} {xb : List Region} (h : EvM F (evB i r) xb l m mo g st) {S : SState} {st1 : MachineState}
    (hm : Match ((evB i r).envAt F.c.k g st.data) S st1.data) {X : Reg64} (hX : S.reg X = some (.ptr 3 0)) :
    reg st1.data X = F.c.ma := by
  refine (hm.regs X _ hX).trans ?_
  show ((evB i r).envAt F.c.k g st.data).base 3 + BitVec.ofInt 64 0 = _
  rw [show ((evB i r).envAt F.c.k g st.data).base 3 = F.c.ma from Env.base_eq (n := 768)
    (show ((evB i r).regions g)[3]? = _ by rw [regions_of h.base (C := evB i r) (rest := [outR]) rfl]; rfl),
    show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]

/-- **`Mem::grow(k)`** from its block, `k` in `X`: the return's join, the objects grown. -/
theorem EvM.growCall [ObPin] (C : EvCallees F.c) (hp : PlacedBut 3626 code F.c.k) (hL : Layout F.c) (hK : KitImage F.c) {i r : Nat}
    (h : EvS F (evB i r) (v :: l) m g st) {S : SState}
    (hwk : run code jumpTargets evCuts (evB i r).i (evB i r).S = some [⟨[], S, .call memGrowLabel r⟩])
    (hmem : S.mem = [⟨0, 0, 8, .retAddr⟩]) (hrsp : S.reg .rsp = some (.ptr 0 0)) (hdi : S.reg .rdi = some (.ptr 3 0))
    {X : Reg64} (hcs : calleeSaved X = true) (hsi : S.reg .rsi = some (.reg X)) (eX : S.reg X = some (.reg X))
    (e13 : S.reg .r13 = some (.reg .r13)) (e14 : S.reg .r14 = some (.reg .r14))
    (hok : callOk2 [] [] memRes (evB i r) (evJ r) 14 S Serial.writable [(3, 0, 768)] [] = true)
    (hcov : ((evB i r).dirty ++ Serial.writable ++ [(3, 0, 768)]).all
      (covered [] (exOf [] memRes) (evB i r) (evJ r)) = true)
    (hk : k < 2 ^ 32) (hu : m.used ≤ k) (hx : reg st.data X = BitVec.ofNat 64 k) (hcur : EvCur F l.length st.data)
    {R : MachineState → Prop} (hR : ∀ st', FailStop (Failed F.c F.p F.n F.yp ∧ ¬ BareMerge F.c) st' → R st')
    (kJ : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvM F (evJ r) [] (v :: l) m (m.grow k) g' st' →
      reg st'.data X = BitVec.ofNat 64 k → FrameC F.c st.data.dmem st'.data.dmem → EvCur F l.length st'.data →
      Eventually (step1 Host.exe) R st') (hi : i ∉ FenceAt.B 3626 code jumpTargets evCuts := by decide +kernel) : Eventually (step1 Host.exe) R st := by
  refine At2.walkB (hi := hi) hp h.at2 hwk ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  refine h.memCall hL hK (r' := 0) (W := fun _ ↦ False) (ret := fun mo' eb _ ↦ mo' = m.grow k ∧ eb = []) hm hmem e13 e14
    hcur hrsp hpc (List.mem_singleton_self _) (fun _ h ↦ h.elim) (fun _ h ↦ h.elim) hok hcov
    (fun hat ↦ hat.grow C hL (mem_arg h hm hdi) ((hm.regs .rsi _ hsi).trans hx) hk hu) hR ?_
  rintro mo' eb g' st' h' ⟨rfl, rfl⟩ hregs hf hcur'
  exact kJ g' st' h' ((hregs X hcs eX).trans hx) hf hcur'

/-- The cell's page is one of the pages. -/
theorem EvM.pageLt [ObPin] (hL : Layout F.c) {r : Nat} (h : EvM F (evJ r) [] l m mo g st) (hlt : k < mo.used) :
    g 66 = BitVec.ofNat 64 mo.pages ∧ mo.pages < 2 ^ 64 ∧ k / pageCells < mo.pages := by
  obtain ⟨-, g66, -, hpg, hcell⟩ := h.cell hL (rest := []) rfl evT_memW
  exact ⟨g66, hpg, (hcell k hlt).1⟩

/-- **From the return to the cell's page's slot.** -/
theorem EvM.growPage [ObPin] (hL : Layout F.c) {r p : Nat} (h : EvM F (evJ r) [] l m mo g st) (hk : k < 2 ^ 32)
    (hlt : k < mo.used) {X : Reg64} (hx : reg st.data X = BitVec.ofNat 64 k) {K : Nat} (hcur : EvCur F K st.data)
    {S : SState} {st' : MachineState} (hm : Match ((evJ r).envAt F.c.k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (F.c.k + p)) (hmem : S.mem = []) (hw : writesWithin S scrLim = true)
    (eax : S.reg .rax = some (.var 65)) (ecx : S.reg .rcx = some (.un (.zext .W16) .W32 (.reg X)))
    (edi : S.reg .rdi = some (.bin .shr .W32 (.un .trunc .W32 (.reg X)) (.lit 16))) (eX : S.reg X = some (.reg X))
    (e13 : S.reg .r13 = some (.reg .r13)) (e14 : S.reg .r14 = some (.reg .r14)) {gs : List (Nat × Sym)}
    (hgs : gs = [(46, .bin .add .W64 (.var 65) (.bin .mul .W64 (.bin .shr .W32 (.un .trunc .W32 (.reg X)) (.lit 16))
      (.lit 8)))])
    (hok : edgeOk2 gs (evJ r) (evPg p .rax) 14 S Serial.writable = true)
    (hcov : ((evJ r).dirty ++ Serial.writable).all (covered gs [] (evJ r) (evPg p .rax)) = true) :
    ∃ g' : Nat → BitVec 64, EvM F (evPg p .rax) [] l m mo g' st' ∧ PgAt k g' ∧
      reg st'.data .rcx = UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 k) ∧ reg st'.data X = BitVec.ofNat 64 k ∧
      st'.data.dmem = st.data.dmem ∧ EvCur F K st'.data := by
  subst hgs
  have eT : (Sym.un .trunc .W32 (.reg X)).eval ((evJ r).envAt F.c.k g st.data) = BitVec.ofNat 64 k :=
    trunc_u32 (x := .reg X) hx hk
  have ed : (Sym.bin .shr .W32 (.un .trunc .W32 (.reg X)) (.lit 16)).eval ((evJ r).envAt F.c.k g st.data) =
      BitVec.ofNat 64 (k / pageCells) := by
    show BinOp.apply .shr .W32 ((Sym.un .trunc .W32 (.reg X)).eval _) (BitVec.ofNat 64 16) = _
    rw [eT, ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get.shr16 hk]
  obtain ⟨h1, h2⟩ := h.toPage hL (rest := []) rfl evT_memW hm hw hpc (fun q hq ↦ by
    obtain rfl := List.mem_singleton.mp hq
    show 45 ≤ 46
    decide) hok hcov rfl rfl hlt (slot_eval (b := .var 65) rfl eT hk) (hm.regs .rax _ eax)
    ((hm.regs .rdi _ edi).trans ed)
  refine ⟨_, h1, h2, (hm.regs .rcx _ ecx).trans ?_, (hm.regs X _ eX).trans hx, hm.dmem_eq_ro h.at2.wf hmem, ?_⟩
  · show UnOp.apply (.zext .W16) .W32 (reg st.data X) = _
    rw [hx]
  · unfold EvCur
    rw [show reg st'.data .r13 = reg st.data .r13 from hm.regs .r13 _ e13]
    exact h.leaf_reg hL (rest := []) rfl hm hw e14 hcur

/-- **`Put`'s cell** past `used`, from `Mem::grow`'s block (`3406`) to the cell's page's slot (`3120`). -/
theorem growP_step [ObPin] (C : EvCallees F.c) (hp : PlacedBut 3626 code F.c.k) (hL : Layout F.c) (hK : KitImage F.c)
    (h : EvS F (evB 3406 3411) (v :: l) m g st) (hput : EvPutOf F v m m k w) (hk : k < 2 ^ 32) (hu : m.used ≤ k)
    (hx : reg st.data .rbx = BitVec.ofNat 64 k) (w1 : WordE st.data.dmem (F.c.R + BitVec.ofNat 64 448) w)
    (w2 : WordE st.data.dmem (F.c.R + BitVec.ofNat 64 704) w) (hcur : EvCur F l.length st.data)
    {R : MachineState → Prop} (hR : ∀ st', FailStop (Failed F.c F.p F.n F.yp ∧ ¬ BareMerge F.c) st' → R st')
    (kP : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvM F (evPg 3120 .rax) [] (v :: l) m (m.grow k) g' st' →
      k < (m.grow k).used → EvPutOf F v m (m.grow k) k w → PgAt k g' →
      reg st'.data .rcx = UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 k) → reg st'.data .rbx = BitVec.ofNat 64 k →
      WordE st'.data.dmem (F.c.R + BitVec.ofNat 64 448) w → WordE st'.data.dmem (F.c.R + BitVec.ofNat 64 704) w →
      EvCur F l.length st'.data → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨esi, edi, ersp, ebx, e12, e13, e14, emem, -⟩ := wB3406_f0
  refine EvM.growCall C hp hL hK h wB3406 emem ersp edi rfl esi ebx
    e13 e14 wB3406_0_3411.1 wB3406_0_3411.2 hk hu hx hcur
    hR fun g1 st1 h1 hx1 hf hcur1 ↦ ?_
  have hlt := grow_used (m := m) k
  obtain ⟨g66, hpg, hpl⟩ := h1.pageLt hL hlt
  have eT : (Sym.un .trunc .W32 (.reg .rbx)).eval ((evJ 3411).envAt F.c.k g1 st1.data) = BitVec.ofNat 64 k :=
    trunc_u32 (x := .reg .rbx) hx1 hk
  obtain ⟨fax, fcx, -, fdi, -, fbx, f12, f13, f14, fmem, fw⟩ := wJ3411_f1
  refine At2.walkB hp h1.at2 wJ3411 ⟨trivial, trivial, trivial⟩
    ⟨fun st2 ⟨hm2, hc2, hpc2⟩ ↦ ?_, fun st2 ⟨hm2, hc2, hpc2⟩ ↦ ?_, trivial⟩
  · have hq := cond_page (E := (evJ 3411).envAt F.c.k g1 st1.data) (b := true) (a := .var 66)
      (k := .un .trunc .W32 (.reg .rbx)) g66 eT hpg hk hc2.1
    exact absurd (hq.mp hpl) (by decide)
  · obtain ⟨g2, h2, q1, q2, q3, q4, q5⟩ := h1.growPage hL hk hlt hx1 hcur1 hm2 hpc2 fmem fw fax fcx fdi fbx f13 f14
      (gs := wJ3411_σ1_3120) rfl wJ3411_1_3120.1 wJ3411_1_3120.2
    exact kP g2 st2 h2 hlt (hput.grow hu) q1 q2 q3 (by rw [q4]; exact hf.wordE (by decide) w1)
      (by rw [q4]; exact hf.wordE (by decide) w2) q5

/-- **A link's second cell** past `used`, from `Mem::grow`'s block (`3432`) to the cell's page's slot (`3269`). -/
theorem growB_step [ObPin] (C : EvCallees F.c) (hp : PlacedBut 3626 code F.c.k) (hL : Layout F.c) (hK : KitImage F.c)
    (h : EvS F (evB 3432 3437) (v :: l) m g st) (hput : EvPutOf F v m m k w) (hk : k < 2 ^ 32) (hu : m.used ≤ k)
    (hx : reg st.data .r12 = BitVec.ofNat 64 k) (w1 : WordE st.data.dmem (F.c.R + BitVec.ofNat 64 528) w)
    (w2 : WordE st.data.dmem (F.c.R + BitVec.ofNat 64 800) w) (hcur : EvCur F l.length st.data)
    {R : MachineState → Prop} (hR : ∀ st', FailStop (Failed F.c F.p F.n F.yp ∧ ¬ BareMerge F.c) st' → R st')
    (kP : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvM F (evPg 3269 .rax) [] (v :: l) m (m.grow k) g' st' →
      k < (m.grow k).used → EvPutOf F v m (m.grow k) k w → PgAt k g' →
      reg st'.data .rcx = UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 k) → reg st'.data .r12 = BitVec.ofNat 64 k →
      WordE st'.data.dmem (F.c.R + BitVec.ofNat 64 528) w → WordE st'.data.dmem (F.c.R + BitVec.ofNat 64 800) w →
      EvCur F l.length st'.data → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨esi, edi, ersp, ebx, e12, e13, e14, emem, -⟩ := wB3432_f0
  refine EvM.growCall C hp hL hK h wB3432 emem ersp edi rfl esi e12
    e13 e14 wB3432_0_3437.1 wB3432_0_3437.2 hk hu hx hcur
    hR fun g1 st1 h1 hx1 hf hcur1 ↦ ?_
  have hlt := grow_used (m := m) k
  obtain ⟨g66, hpg, hpl⟩ := h1.pageLt hL hlt
  have eT : (Sym.un .trunc .W32 (.reg .r12)).eval ((evJ 3437).envAt F.c.k g1 st1.data) = BitVec.ofNat 64 k :=
    trunc_u32 (x := .reg .r12) hx1 hk
  obtain ⟨fax, fcx, -, fdi, -, fbx, f12, f13, f14, fmem, fw⟩ := wJ3437_f0
  refine At2.walkB hp h1.at2 wJ3437 ⟨trivial, trivial, trivial⟩
    ⟨fun st2 ⟨hm2, hc2, hpc2⟩ ↦ ?_, fun st2 ⟨hm2, hc2, hpc2⟩ ↦ ?_, trivial⟩
  · obtain ⟨g2, h2, q1, q2, q3, q4, q5⟩ := h1.growPage hL hk hlt hx1 hcur1 hm2 hpc2 fmem fw fax fcx fdi f12 f13 f14
      (gs := wJ3437_σ0_3269) rfl wJ3437_0_3269.1 wJ3437_0_3269.2
    exact kP g2 st2 h2 hlt (hput.grow hu) q1 q2 q3 (by rw [q4]; exact hf.wordE (by decide) w1)
      (by rw [q4]; exact hf.wordE (by decide) w2) q5
  · have hq := cond_page (E := (evJ 3437).envAt F.c.k g1 st1.data) (b := true) (a := .var 66)
      (k := .un .trunc .W32 (.reg .r12)) g66 eT hpg hk (congrArg Bool.not hc2.1)
    exact absurd (hq.mp hpl) (by decide)

/-- **A link's first cell** past `used`, from `Mem::grow`'s block (`3444`) to the cell's page's slot (`3334`). -/
theorem growA_step [ObPin] (C : EvCallees F.c) (hp : PlacedBut 3626 code F.c.k) (hL : Layout F.c) (hK : KitImage F.c)
    (h : EvS F (evB 3444 3449) (v :: l) m g st) (hput : EvPutOf F v m m k w) (hk : k < 2 ^ 32) (hu : m.used ≤ k)
    (hx : reg st.data .rbx = BitVec.ofNat 64 k) (w1 : WordE st.data.dmem (F.c.R + BitVec.ofNat 64 528) w)
    (w2 : WordE st.data.dmem (F.c.R + BitVec.ofNat 64 800) w) (hcur : EvCur F l.length st.data)
    {R : MachineState → Prop} (hR : ∀ st', FailStop (Failed F.c F.p F.n F.yp ∧ ¬ BareMerge F.c) st' → R st')
    (kP : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvM F (evPg 3334 .rax) [] (v :: l) m (m.grow k) g' st' →
      k < (m.grow k).used → EvPutOf F v m (m.grow k) k w → PgAt k g' →
      reg st'.data .rcx = UnOp.apply (.zext .W16) .W32 (BitVec.ofNat 64 k) → reg st'.data .rbx = BitVec.ofNat 64 k →
      WordE st'.data.dmem (F.c.R + BitVec.ofNat 64 528) w → WordE st'.data.dmem (F.c.R + BitVec.ofNat 64 800) w →
      EvCur F l.length st'.data → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨esi, edi, ersp, ebx, e12, e13, e14, emem, -⟩ := wB3444_f0
  refine EvM.growCall C hp hL hK h wB3444 emem ersp edi rfl esi ebx
    e13 e14 wB3444_0_3449.1 wB3444_0_3449.2 hk hu hx hcur
    hR fun g1 st1 h1 hx1 hf hcur1 ↦ ?_
  have hlt := grow_used (m := m) k
  obtain ⟨g66, hpg, hpl⟩ := h1.pageLt hL hlt
  have eT : (Sym.un .trunc .W32 (.reg .rbx)).eval ((evJ 3449).envAt F.c.k g1 st1.data) = BitVec.ofNat 64 k :=
    trunc_u32 (x := .reg .rbx) hx1 hk
  obtain ⟨fax, fcx, -, fdi, -, fbx, f12, f13, f14, fmem, fw⟩ := wJ3449_f0
  refine At2.walkB hp h1.at2 wJ3449 ⟨trivial, trivial, trivial⟩
    ⟨fun st2 ⟨hm2, hc2, hpc2⟩ ↦ ?_, fun st2 ⟨hm2, hc2, hpc2⟩ ↦ ?_, trivial⟩
  · obtain ⟨g2, h2, q1, q2, q3, q4, q5⟩ := h1.growPage hL hk hlt hx1 hcur1 hm2 hpc2 fmem fw fax fcx fdi fbx f13 f14
      (gs := wJ3449_σ0_3334) rfl wJ3449_0_3334.1 wJ3449_0_3334.2
    exact kP g2 st2 h2 hlt (hput.grow hu) q1 q2 q3 (by rw [q4]; exact hf.wordE (by decide) w1)
      (by rw [q4]; exact hf.wordE (by decide) w2) q5
  · have hq := cond_page (E := (evJ 3449).envAt F.c.k g1 st1.data) (b := true) (a := .var 66)
      (k := .un .trunc .W32 (.reg .rbx)) g66 eT hpg hk (congrArg Bool.not hc2.1)
    exact absurd (hq.mp hpl) (by decide)

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
