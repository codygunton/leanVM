module

public import ProverX64V3Clmul.Execute.SegRun.Top.Fences
public import ProverX64V3Clmul.Runtime.FailStop
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvErr
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvGrown
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.EvUnw
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.TailModel

/-!
# The merge's events in `segments::run` (x86-64): the calls of an event

An event's store leaves `Mem::spread` (a linked cell) and `Mem::conflict` (a cell of another word) to a call, a link of
two unwritten cells `Mem::link`. This module takes each call from its block to the next event's head (`3064`) or to the
failure's exit (`4339`):

- `EvM.errCall`: a call with a `Result` at `R + 1024`, for the six sites;
- `linkCall_step` (`3058`);
- `putSpread_step` (`3146`), `putConflict_step` (`3387`): a `Put`'s;
- `linkOk_step` (`3383`, no error), `linkSpreadRet` (`3467`), `spreadB_step` (`3366`), `spreadA_step` (`3460`),
  `conflictB_step` (`3284`), `conflictA_step` (`3412`): a link's store to its second and to its first cell.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverX64V3Clmul.Runtime (FailStop)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open LeanVM.Parameters (E)
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (Event replay bounds_length)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Execute.SegWalk (WordE errBytes)
open ProverX64V3Clmul.Execute.SegRun.Top.Serial (inLim_win)

public section

variable [Host] {F : EvFix} {A : Cut2} {l : List Event} {m mo : Mem GPow} {g : Nat → BitVec 64}
  {st st1 : MachineState} {v : Event} {eb : List Region} {a b k : Nat} {w : E}

/-- **An event whose replay fails makes the dispatch fail.** -/
theorem EvM.failed [ObPin] (h : EvM F A eb (v :: l) m mo g st) (hno : EvAll F fun sk ↦ replay sk m v = none) :
    Failed F.c F.p F.n F.yp := by
  obtain ⟨_, _, _, hE⟩ := id h.ev
  obtain ⟨s', gs, w, gj, ob, obl, hO, -, hmg, -⟩ := hE.model
  have hbs : (Pass.bs F.n F.c.threads).length - 1 = gs.length := by
    unfold Pass.bs
    rw [bounds_length, hO.len, Nat.add_sub_cancel]
  exact .inr ⟨s', gs, hO.segs, mergeAll_none hO.merged hO.gj' (by
    rw [hbs]
    exact hmg.trans (mergeEvs_none (hno s' gs w gj hO.segs hO.gj')))⟩

/-! ## A call with a result -/

/-- **The loop's registers across a leaf** of scratch writes that keeps R13 and R14. -/
theorem EvM.leaf_cur [ObPin] (hL : Layout F.c) (h : EvM F A eb l m mo g st) {rest : List (Nat × Nat)}
    (hrs : A.rs = Serial.baseRs ++ outR :: rest) {S : SState}
    (hm : Match (A.envAt F.c.k g st.data) S st1.data) (hw : writesWithin S scrLim = true)
    (e13 : S.reg .r13 = some (.reg .r13)) (e14 : S.reg .r14 = some (.reg .r14)) {K : Nat}
    (hcur : EvCur F K st.data) : EvCur F K st1.data := by
  unfold EvCur
  rw [show reg st1.data .r13 = reg st.data .r13 from hm.regs .r13 _ e13]
  exact h.leaf_reg hL hrs hm hw e14 hcur

/-- **A call whose result goes to `R + 1024`** (`Mem::spread`, `Mem::conflict`), the cell `k` in the register `X`, the
word at `R + o`: at the return's cut `r`, the callee's memory and its error's blocks, the result `ret`. -/
theorem EvM.errCall [ObPin] (hp : PlacedBut 3626 code F.c.k) (hL : Layout F.c) (hK : KitImage F.c) {i r r' : Nat}
    (h : EvM F (evB i r) [] l m mo g st) {S : SState} {lab : Label}
    (hwk : run code jumpTargets evCuts (evB i r).i (evB i r).S = some [⟨[], S, .call lab r⟩])
    (hmem : S.mem = [⟨0, 0, 8, .retAddr⟩]) (hrsp : S.reg .rsp = some (.ptr 0 0)) (hsi : S.reg .rsi = some (.ptr 3 0))
    (hdi : S.reg .rdi = some (.ptr 0 (1032 : Nat))) {o : Nat} (hcx : S.reg .rcx = some (.ptr 0 (o + 8 : Nat)))
    {X : Reg64} (hdx : S.reg .rdx = some (.un .trunc .W32 (.reg X))) (e13 : S.reg .r13 = some (.reg .r13))
    (e14 : S.reg .r14 = some (.reg .r14))
    (hok : callOk2 [] [] memRes (evB i r) (evB r r') 14 S Serial.writable [(3, 0, 768), (0, 1032, 1136)] [] = true)
    (hcov : ((evB i r).dirty ++ Serial.writable ++ [(3, 0, 768), (0, 1032, 1136)]).all
      (covered [] (exOf [] memRes) (evB i r) (evB r r')) = true)
    (hk : k < 2 ^ 32) (hx : reg st.data X = BitVec.ofNat 64 k) (ho : o + 24 ≤ 1024)
    (hw : WordE st.data.dmem (F.c.R + BitVec.ofNat 64 o) w) {K : Nat} (hcur : EvCur F K st.data)
    {ret : Mem GPow → List Region → MachineData → Prop}
    (hcall : ∀ {σ : RtState} {hm0 : MemHdrs} {tb : Option GPowHdr} {rest : List Region} {d : MachineData},
      AtCall F.c σ hm0 (gless mo) tb rest d → reg d .rsi = F.c.ma → reg d .rdi = F.c.R + 1024#64 →
      reg d .rcx = F.c.R + BitVec.ofNat 64 o → reg d .rdx = BitVec.ofNat 64 k →
      WordE d.dmem (F.c.R + BitVec.ofNat 64 o) w →
      CalleeRun (Failed F.c F.p F.n F.yp ∧ ¬ BareMerge F.c) F.c σ hm0 (gless mo) tb rest (InRange (F.c.R + 1024#64) errBytes) ret lab d)
    {R : MachineState → Prop} (hR : ∀ st', FailStop (Failed F.c F.p F.n F.yp ∧ ¬ BareMerge F.c) st' → R st')
    (kB : ∀ (mo' : Mem GPow) (eb : List Region) (g' : Nat → BitVec 64) (st' : MachineState),
      EvM F (evB r r') eb l m mo' g' st' → ret mo' eb st'.data → EvCur F K st'.data →
      Eventually (step1 Host.exe) R st') (hi : i ∉ FenceAt.B 3626 code jumpTargets evCuts := by decide +kernel) : Eventually (step1 Host.exe) R st := by
  have h0 := h.reg0 (rest := []) rfl
  obtain ⟨_, _, _, hE⟩ := id h.ev
  have hnw : NoWrap (F.c.R - 8#64) 2456 := hE.env.objs.1.1 (F.c.R - 8#64, 2456) (by simp)
  refine At2.walkB (hi := hi) hp h.at2 hwk ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have adi : reg st1.data .rdi = F.c.R + 1024#64 :=
    ((hm.regs .rdi _ hdi).trans (eval_ptr h0 1032)).trans (frame_add F.c 1024)
  have acx : reg st1.data .rcx = F.c.R + BitVec.ofNat 64 o :=
    ((hm.regs .rcx _ hcx).trans (eval_ptr h0 (o + 8))).trans (frame_add F.c o)
  have adx : reg st1.data .rdx = BitVec.ofNat 64 k := (hm.regs .rdx _ hdx).trans (trunc_u32 (x := .reg X) hx hk)
  have aw : WordE st1.data.dmem (F.c.R + BitVec.ofNat 64 o) w :=
    wordE_frame (by omega) hw fun u hu ↦ call_frame h.at2 h0 hnw hm hmem hu
  refine h.memCall hL hK (W := InRange (F.c.R + 1024#64) errBytes) (ret := ret) hm hmem e13 e14 hcur hrsp hpc
    List.mem_cons_self (fun _ h ↦ h) (fun q hq ↦ ?_) hok hcov
    (fun hat ↦ hcall hat (mem_arg h hm hsi) adi acx adx aw) hR
    fun mo' eb g' st' h' hret _ _ hcur' ↦ kB mo' eb g' st' h' hret hcur'
  refine inLim_win h0 hnw (o := 1032) (n := errBytes) (by decide) ?_ (.tail _ (.head _))
  rw [show F.c.R - 8#64 + BitVec.ofNat 64 1032 = F.c.R + 1024#64 from frame_add F.c 1024]
  exact hq

/-- The result's word `-1` is no error's capacity. -/
theorem errCap [ObPin] (h : EvM F A eb l m mo g st) {rest : List (Nat × Nat)} (hrs : A.rs = Serial.baseRs ++ outR :: rest)
    (he : ErrRes F.c st.data.dmem eb) {b : Bool}
    (hc : (SBool.cmp .eq .W64 (.load 0 1032 8) (.lit 18446744073709551615)).eval (A.envAt F.c.k g st.data) = b) :
    b = false := by
  obtain ⟨_, _, ⟨cap, _, hcap, hlt, -⟩, -⟩ := he
  have eC : (Sym.load 0 1032 8).eval (A.envAt F.c.k g st.data) = BitVec.ofNat 64 cap :=
    frame_load (Env.base_eq (h.reg0 hrs)) (o := 1024) hcap
  cases b
  · rfl
  · exact absurd (eC.symm.trans ((cond_eq64 hc).mpr rfl)) (capNe hlt)

/-- The same test negated. -/
theorem errCapNot [ObPin] (h : EvM F A eb l m mo g st) {rest : List (Nat × Nat)} (hrs : A.rs = Serial.baseRs ++ outR :: rest)
    (he : ErrRes F.c st.data.dmem eb) {b : Bool}
    (hc : (SBool.not (.cmp .eq .W64 (.load 0 1032 8) (.lit 18446744073709551615))).eval (A.envAt F.c.k g st.data) = b) :
    b = true :=
  hc.symm.trans (congrArg Bool.not (errCap h hrs he rfl))

/-- The result's word `-1`: no error. -/
theorem okCap [ObPin] (h : EvM F A eb l m mo g st) {rest : List (Nat × Nat)} (hrs : A.rs = Serial.baseRs ++ outR :: rest)
    (hw : WordAt st.data.dmem (F.c.R + 1024#64) 8 (2 ^ 64 - 1)) {b : Bool}
    (hc : (SBool.cmp .eq .W64 (.load 0 1032 8) (.lit 18446744073709551615)).eval (A.envAt F.c.k g st.data) = b) :
    b = true := by
  have eC : (Sym.load 0 1032 8).eval (A.envAt F.c.k g st.data) = BitVec.ofNat 64 (2 ^ 64 - 1) :=
    frame_load (Env.base_eq (h.reg0 hrs)) (o := 1024) hw
  exact (cond_eq64 hc).mp (eC.trans (by norm_num))

/-! ## `Mem::link` -/

/-- **`Mem::link(a, b)`** from its block (`3058`): the next event's head, the two cells linked. -/
theorem linkCall_step [ObPin] (C : EvCallees F.c) (hp : PlacedBut 3626 code F.c.k) (hL : Layout F.c) (hK : KitImage F.c)
    (h : EvS F (evB 3058 3064) (v :: l) m g st) (hrp : EvAll F fun sk ↦ replay sk m v = some (m.link a b))
    (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hax : reg st.data .rbx = BitVec.ofNat 64 a)
    (hbx : reg st.data .r12 = BitVec.ofNat 64 b) (hcur : EvCur F l.length st.data)
    {R : MachineState → Prop} (hR : ∀ st', FailStop (Failed F.c F.p F.n F.yp ∧ ¬ BareMerge F.c) st' → R st')
    (kL : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvS F (evJ 3064) l (m.link a b) g' st' →
      EvCur F l.length st'.data → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨edx, esi, edi, ersp, -, -, e13, e14, emem, -⟩ := wB3058_f0
  refine At2.walkB hp h.at2 wB3058 ⟨rfl, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  refine h.memCall hL hK (r' := 0) (W := fun _ ↦ False) (ret := fun mo' eb _ ↦ mo' = m.link a b ∧ eb = []) hm emem
    e13 e14 hcur ersp hpc (List.mem_singleton_self _) (fun _ h ↦ h.elim) (fun _ h ↦ h.elim) wB3058_0_3064.1
    wB3058_0_3064.2 (fun hat ↦ hat.link C hL (mem_arg h hm edi)
      ((hm.regs .rsi _ esi).trans (trunc_u32 (x := .reg .rbx) hax ha))
      ((hm.regs .rdx _ edx).trans (trunc_u32 (x := .reg .r12) hbx hb)) ha hb fun k ↦ by
        obtain ⟨_, _, _, hE⟩ := h.ev
        have := hE.room k
        omega) hR ?_
  rintro mo' eb g' st' h' ⟨rfl, rfl⟩ _ _ hcur'
  exact kL g' st' (h'.step hrp) hcur'

/-! ## A `Put`'s calls -/

/-- **A `Put`'s `Mem::spread`** from its block (`3146`), the word stored: the next event's head with the word carried,
or the failure's exit. -/
theorem putSpread_step [ObPin] (C : EvCallees F.c) (D : EvDrops F.c) (hp : PlacedBut 3626 code F.c.k) (hL : Layout F.c)
    (hK : KitImage F.c) (h : EvM F (evB 3146 3152) [] (v :: l) m mo g st)
    (hrp : EvAll F fun sk ↦ replay sk m v = (mo.spread k w).toOption) (hk : k < 2 ^ 32)
    (hx : reg st.data .rbx = BitVec.ofNat 64 k) (hw : WordE st.data.dmem (F.c.R + BitVec.ofNat 64 704) w)
    (hcur : EvCur F l.length st.data) {R : MachineState → Prop} (hR : ∀ st', FailStop (Failed F.c F.p F.n F.yp ∧ ¬ BareMerge F.c) st' → R st')
    (kL : ∀ (m' : Mem GPow) (g' : Nat → BitVec 64) (st' : MachineState), EvS F (evJ 3064) l m' g' st' →
      EvCur F l.length st'.data → Eventually (step1 Host.exe) R st')
    (kF : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvFail F g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨ecx, edx, esi, edi, ersp, -, -, e13, e14, emem, -⟩ := wB3146_f0
  refine h.errCall hp hL hK (r' := 3166) (o := 704) (ret := fun mo' eb d ↦ SpreadRes F.c mo k w mo' eb d.dmem) wB3146
    emem ersp esi edi ecx edx e13 e14 wB3146_0_3152.1 wB3146_0_3152.2 hk hx (by decide) hw hcur
    (fun hat a1 a2 a3 a4 a5 ↦ hat.spread C hL (fun hn ↦ h.failed fun s' gs w' gj q1 q2 ↦ (hrp s' gs w' gj q1 q2).trans hn) a1 a2 a3 a4 hk
      (by decide) a5) hR
    fun mo' eb g1 st1 h1 hres hcur1 ↦ ?_
  rcases hres with ⟨hok, rfl, hword⟩ | ⟨hno, he⟩
  · obtain ⟨-, -, -, f13, f14, -, fw⟩ := wB3152_f0
    refine At2.walkB hp h1.at2 wB3152 ⟨trivial, rfl, trivial⟩ ⟨fun st2 ⟨hm2, _, hpc2⟩ ↦ ?_, fun st2 ⟨_, hc2, _⟩ ↦ ?_,
      trivial⟩
    · have h2 := h1.toJoin hL (rest := []) rfl hm2 fw hpc2 wB3152_0_3064.1 wB3152_0_3064.2
      exact kL mo' g1 st2 (h2.step fun s' gs w' gj a1 a2 ↦ (hrp s' gs w' gj a1 a2).trans (by rw [hok]; rfl))
        (h1.leaf_cur hL (rest := []) rfl hm2 fw f13 f14 hcur1)
    · exact absurd (okCap h1 (rest := []) rfl hword hc2.1) Bool.false_ne_true
  · exact putSpreadErr D hp hL hK h1 he (fun s' gs w' gj a1 a2 ↦ (hrp s' gs w' gj a1 a2).trans hno) kF

/-- **A `Put` to a cell of another word** from `Mem::conflict`'s block (`3387`): the failure's exit. -/
theorem putConflict_step [ObPin] (C : EvCallees F.c) (D : EvDrops F.c) (hp : PlacedBut 3626 code F.c.k) (hL : Layout F.c)
    (hK : KitImage F.c) (h : EvM F (evB 3387 3394) [] (v :: l) m mo g st) (hno : EvAll F fun sk ↦ replay sk m v = none)
    (hlt : k < mo.used) (hk : k < 2 ^ 32) (hx : reg st.data .rbx = BitVec.ofNat 64 k)
    (hw : WordE st.data.dmem (F.c.R + BitVec.ofNat 64 448) w) (hcur : EvCur F l.length st.data)
    {R : MachineState → Prop} (hR : ∀ st', FailStop (Failed F.c F.p F.n F.yp ∧ ¬ BareMerge F.c) st' → R st')
    (kF : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvFail F g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨ecx, edx, esi, edi, ersp, -, -, e13, e14, emem, -⟩ := wB3387_f0
  have hF := h.failed hno
  exact h.errCall hp hL hK (r' := 0) (o := 448) (ret := fun mo' eb d ↦ mo' = mo ∧ ErrRes F.c d.dmem eb) wB3387
    emem ersp esi edi ecx edx e13 e14 wB3387_0_3394.1 wB3387_0_3394.2 hk hx (by decide) hw hcur
    (fun hat a1 a2 a3 a4 a5 ↦ hat.conflict C hF hL a1 a2 a3 a4 hlt hk (by decide) a5) hR
    fun _ _ _ _ h1 hres _ ↦ putConflictErr D hp hL hK h1 hres.2 hno kF

/-! ## A link's calls -/

/-- **A link's store without an error**, from its join (`3383`): the next event's head. -/
theorem linkOk_step [ObPin] (hp : PlacedBut 3626 code F.c.k) (hL : Layout F.c) (h : EvS F (evJ 3383) l m g st)
    (hax : reg st.data .rax = okRax) (hcur : EvCur F l.length st.data) {R : MachineState → Prop}
    (kL : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvS F (evJ 3064) l m g' st' →
      EvCur F l.length st'.data → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨-, -, -, f13, f14, -, fw⟩ := wJ3383_f0
  refine At2.walkB hp h.at2 wJ3383 ⟨trivial, trivial, trivial⟩ ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, fun st1 ⟨_, hc1, _⟩ ↦ ?_,
    trivial⟩
  · exact kL _ st1 (h.toJoin hL (rest := []) rfl hm1 fw hpc1 wJ3383_0_3064.1 wJ3383_0_3064.2)
      (h.leaf_cur hL (rest := []) rfl hm1 fw f13 f14 hcur)
  · exact absurd ((cond_eq64 (y := .lit 18446744073709551615) hc1.1).mp hax) Bool.false_ne_true

/-- **A link's `Mem::spread`** from its return (`3467`): the next event's head with the word carried, or the failure's
exit. -/
theorem linkSpreadRet [ObPin] (D : EvDrops F.c) (hp : PlacedBut 3626 code F.c.k) (hL : Layout F.c) (hK : KitImage F.c)
    {mo' : Mem GPow} (h : EvM F (evJ 3467) eb (v :: l) m mo' g st)
    (hrp : EvAll F fun sk ↦ replay sk m v = (mo.spread k w).toOption) (hres : SpreadRes F.c mo k w mo' eb st.data.dmem)
    (hcur : EvCur F l.length st.data) {R : MachineState → Prop}
    (kL : ∀ (m' : Mem GPow) (g' : Nat → BitVec 64) (st' : MachineState), EvS F (evJ 3064) l m' g' st' →
      EvCur F l.length st'.data → Eventually (step1 Host.exe) R st')
    (kF : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvFail F g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  rcases hres with ⟨hok, rfl, hword⟩ | ⟨hno, he⟩
  · obtain ⟨fax, -, -, -, f13, f14, -, fw⟩ := wJ3467_f0
    refine At2.walkB hp h.at2 wJ3467 ⟨trivial, trivial, trivial⟩ ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, fun st1 ⟨_, hc1, _⟩ ↦ ?_,
      trivial⟩
    · have h1 := h.toJoin hL (rest := []) rfl hm1 fw hpc1 wJ3467_0_3383.1 wJ3467_0_3383.2
      exact linkOk_step hp hL
        (h1.step fun s' gs w' gj a1 a2 ↦ (hrp s' gs w' gj a1 a2).trans (by rw [hok]; rfl)) (hm1.regs .rax _ fax)
        (h.leaf_cur hL (rest := []) rfl hm1 fw f13 f14 hcur) (kL mo')
    · exact absurd (okCap h (rest := []) rfl hword hc1.1) Bool.false_ne_true
  · obtain ⟨fax, -, -, -, -, -, -, fmem, fw⟩ := wJ3467_f1
    refine At2.walkB hp h.at2 wJ3467 ⟨trivial, trivial, trivial⟩ ⟨fun st1 ⟨_, hc1, _⟩ ↦ ?_, fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_,
      trivial⟩
    · exact absurd (errCap h (rest := []) rfl he hc1.1).symm Bool.false_ne_true
    · exact linkErr D hp hL hK (h.toJoin hL (rest := []) rfl hm1 fw hpc1 wJ3467_1_3383.1 wJ3467_1_3383.2)
        (h.errParts (rest := []) rfl he hm1 fax fmem (by decide +kernel) (.tail _ (.tail _ (.tail _ (.head _))))
          (.tail _ (.tail _ (.head _)))) (fun s' gs w' gj a1 a2 ↦ (hrp s' gs w' gj a1 a2).trans hno) kF

/-- **A link's `Mem::spread` from its second cell** (`3366`). -/
theorem spreadB_step [ObPin] (C : EvCallees F.c) (D : EvDrops F.c) (hp : PlacedBut 3626 code F.c.k) (hL : Layout F.c)
    (hK : KitImage F.c) (h : EvM F (evB 3366 3373) [] (v :: l) m mo g st)
    (hrp : EvAll F fun sk ↦ replay sk m v = (mo.spread k w).toOption) (hk : k < 2 ^ 32)
    (hx : reg st.data .r12 = BitVec.ofNat 64 k) (hw : WordE st.data.dmem (F.c.R + BitVec.ofNat 64 800) w)
    (hcur : EvCur F l.length st.data) {R : MachineState → Prop} (hR : ∀ st', FailStop (Failed F.c F.p F.n F.yp ∧ ¬ BareMerge F.c) st' → R st')
    (kL : ∀ (m' : Mem GPow) (g' : Nat → BitVec 64) (st' : MachineState), EvS F (evJ 3064) l m' g' st' →
      EvCur F l.length st'.data → Eventually (step1 Host.exe) R st')
    (kF : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvFail F g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨ecx, edx, esi, edi, ersp, -, -, e13, e14, emem, -⟩ := wB3366_f0
  refine h.errCall hp hL hK (r' := 0) (o := 800) (ret := fun mo' eb d ↦ SpreadRes F.c mo k w mo' eb d.dmem) wB3366
    emem ersp esi edi ecx edx e13 e14 wB3366_0_3373.1 wB3366_0_3373.2 hk hx (by decide) hw hcur
    (fun hat a1 a2 a3 a4 a5 ↦ hat.spread C hL (fun hn ↦ h.failed fun s' gs w' gj q1 q2 ↦ (hrp s' gs w' gj q1 q2).trans hn) a1 a2 a3 a4 hk
      (by decide) a5) hR
    fun mo' eb g1 st1 h1 hres hcur1 ↦ ?_
  obtain ⟨-, -, -, f13, f14, fmem, fw⟩ := wJ3373_f0
  refine At2.walkB hp h1.at2 wJ3373 ⟨trivial, trivial⟩ ⟨fun st2 ⟨hm2, _, hpc2⟩ ↦ ?_, trivial⟩
  exact linkSpreadRet D hp hL hK (h1.toJoin hL (rest := []) rfl hm2 fw hpc2 wJ3373_0_3467.1 wJ3373_0_3467.2) hrp
    (by rw [hm2.dmem_eq_ro h1.at2.wf fmem]; exact hres) (h1.leaf_cur hL (rest := []) rfl hm2 fw f13 f14 hcur1) kL kF

/-- **A link's `Mem::spread` from its first cell** (`3460`). -/
theorem spreadA_step [ObPin] (C : EvCallees F.c) (D : EvDrops F.c) (hp : PlacedBut 3626 code F.c.k) (hL : Layout F.c)
    (hK : KitImage F.c) (h : EvM F (evB 3460 3467) [] (v :: l) m mo g st)
    (hrp : EvAll F fun sk ↦ replay sk m v = (mo.spread k w).toOption) (hk : k < 2 ^ 32)
    (hx : reg st.data .rbx = BitVec.ofNat 64 k) (hw : WordE st.data.dmem (F.c.R + BitVec.ofNat 64 800) w)
    (hcur : EvCur F l.length st.data) {R : MachineState → Prop} (hR : ∀ st', FailStop (Failed F.c F.p F.n F.yp ∧ ¬ BareMerge F.c) st' → R st')
    (kL : ∀ (m' : Mem GPow) (g' : Nat → BitVec 64) (st' : MachineState), EvS F (evJ 3064) l m' g' st' →
      EvCur F l.length st'.data → Eventually (step1 Host.exe) R st')
    (kF : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvFail F g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨ecx, edx, esi, edi, ersp, -, -, e13, e14, emem, -⟩ := wB3460_f0
  exact h.errCall hp hL hK (r' := 0) (o := 800) (ret := fun mo' eb d ↦ SpreadRes F.c mo k w mo' eb d.dmem) wB3460
    emem ersp esi edi ecx edx e13 e14 wB3460_0_3467.1 wB3460_0_3467.2 hk hx (by decide) hw hcur
    (fun hat a1 a2 a3 a4 a5 ↦ hat.spread C hL (fun hn ↦ h.failed fun s' gs w' gj q1 q2 ↦ (hrp s' gs w' gj q1 q2).trans hn) a1 a2 a3 a4 hk
      (by decide) a5) hR
    fun _ _ _ _ h1 hres hcur1 ↦ linkSpreadRet D hp hL hK h1 hrp hres hcur1 kL kF

/-- **A link's store to its second cell, of another word**, from `Mem::conflict`'s block (`3284`): the failure's
exit. -/
theorem conflictB_step [ObPin] (C : EvCallees F.c) (D : EvDrops F.c) (hp : PlacedBut 3626 code F.c.k) (hL : Layout F.c)
    (hK : KitImage F.c) (h : EvM F (evB 3284 3291) [] (v :: l) m mo g st) (hno : EvAll F fun sk ↦ replay sk m v = none)
    (hlt : k < mo.used) (hk : k < 2 ^ 32) (hx : reg st.data .r12 = BitVec.ofNat 64 k)
    (hw : WordE st.data.dmem (F.c.R + BitVec.ofNat 64 528) w) (hcur : EvCur F l.length st.data)
    {R : MachineState → Prop} (hR : ∀ st', FailStop (Failed F.c F.p F.n F.yp ∧ ¬ BareMerge F.c) st' → R st')
    (kF : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvFail F g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨ecx, edx, esi, edi, ersp, -, -, e13, e14, emem, -⟩ := wB3284_f0
  have hF := h.failed hno
  refine h.errCall hp hL hK (r' := 0) (o := 528) (ret := fun mo' eb d ↦ mo' = mo ∧ ErrRes F.c d.dmem eb) wB3284
    emem ersp esi edi ecx edx e13 e14 wB3284_0_3291.1 wB3284_0_3291.2 hk hx (by decide) hw hcur
    (fun hat a1 a2 a3 a4 a5 ↦ hat.conflict C hF hL a1 a2 a3 a4 hlt hk (by decide) a5) hR
    fun _ eb _ st1 h1 ⟨_, he⟩ _ ↦ ?_
  obtain ⟨fax, -, -, -, -, -, -, -, fmem, fw⟩ := wJ3291_f0
  refine At2.walkB hp h1.at2 wJ3291 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st2 ⟨hm2, _, hpc2⟩ ↦ ?_,
    fun _ ⟨_, hc2, _⟩ ↦ absurd (errCapNot h1 (rest := []) rfl he hc2.2.1) Bool.false_ne_true,
    fun _ ⟨_, hc2, _⟩ ↦ absurd (errCapNot h1 (rest := []) rfl he hc2.2.1) Bool.false_ne_true, trivial⟩
  exact linkErr D hp hL hK (h1.toJoin hL (rest := []) rfl hm2 fw hpc2 wJ3291_0_3383.1 wJ3291_0_3383.2)
    (h1.errParts (rest := []) rfl he hm2 fax fmem (by decide +kernel) (.head _)
      (.tail _ (.tail _ (.tail _ (.head _))))) hno kF

/-- **A link's store to its first cell, of another word**, from `Mem::conflict`'s block (`3412`): the failure's
exit. -/
theorem conflictA_step [ObPin] (C : EvCallees F.c) (D : EvDrops F.c) (hp : PlacedBut 3626 code F.c.k) (hL : Layout F.c)
    (hK : KitImage F.c) (h : EvM F (evB 3412 3419) [] (v :: l) m mo g st) (hno : EvAll F fun sk ↦ replay sk m v = none)
    (hlt : k < mo.used) (hk : k < 2 ^ 32) (hx : reg st.data .rbx = BitVec.ofNat 64 k)
    (hw : WordE st.data.dmem (F.c.R + BitVec.ofNat 64 528) w) (hcur : EvCur F l.length st.data)
    {R : MachineState → Prop} (hR : ∀ st', FailStop (Failed F.c F.p F.n F.yp ∧ ¬ BareMerge F.c) st' → R st')
    (kF : ∀ (g' : Nat → BitVec 64) (st' : MachineState), EvFail F g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨ecx, edx, esi, edi, ersp, -, -, e13, e14, emem, -⟩ := wB3412_f0
  have hF := h.failed hno
  refine h.errCall hp hL hK (r' := 0) (o := 528) (ret := fun mo' eb d ↦ mo' = mo ∧ ErrRes F.c d.dmem eb) wB3412
    emem ersp esi edi ecx edx e13 e14 wB3412_0_3419.1 wB3412_0_3419.2 hk hx (by decide) hw hcur
    (fun hat a1 a2 a3 a4 a5 ↦ hat.conflict C hF hL a1 a2 a3 a4 hlt hk (by decide) a5) hR
    fun _ eb _ st1 h1 ⟨_, he⟩ _ ↦ ?_
  obtain ⟨fax, -, -, -, -, -, -, -, fmem, fw⟩ := wJ3419_f1
  refine At2.walkB hp h1.at2 wJ3419 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun _ ⟨_, hc2, _⟩ ↦ absurd (errCap h1 (rest := []) rfl he hc2.2.1).symm Bool.false_ne_true,
    fun _ ⟨_, hc2, _⟩ ↦ absurd (errCap h1 (rest := []) rfl he hc2.2.1).symm Bool.false_ne_true,
    fun st2 ⟨hm2, _, hpc2⟩ ↦ ?_, trivial⟩
  exact linkErr D hp hL hK (h1.toJoin hL (rest := []) rfl hm2 fw hpc2 wJ3419_1_3383.1 wJ3419_1_3383.2)
    (h1.errParts (rest := []) rfl he hm2 fax fmem (by decide +kernel) (.head _)
      (.tail _ (.tail _ (.tail _ (.head _))))) hno kF

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
