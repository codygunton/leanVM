module

public import Elf.X64.Sym.Cfg.Call2
public import ProverAsm.Heavy
public import ProverAsm.Model.Execute.GPow
public import ProverAsm.Model.Segments.E3Facts
public import ProverX64V3Clmul.Execute.SegRun.Top.AllocCall
public import ProverX64V3Clmul.Execute.SegRun.Top.PoolAt
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Back
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalkCall
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.WalkRet
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.Edge
public import ProverX64V3Clmul.Execute.SegRun.Top.Prep.Call

/-!
# `segments::run`'s serial part (x86-64): a call of `walk::<Mem>` between two templates

`AtWalk`: at the entry of `walk::<Mem>`, with its precondition; `at_walk`: the leaf of a walk at a template that calls it is there.

`WalkBack`: the return of such a call, with the contract's precondition at the call and its postcondition here. `walk_call_back`: `walk_call`, where the state after the call is also this return.

`walk_call`: from the leaf of a walk at a template that calls `walk::<Mem>` with the objects, the
result at body `1024` and the stop at `1744`, to the template at its return, with `Walked` (the
objects at the model's state, `segments::run`'s precondition there), or the run stops. The callee
writes the result's window, the objects, the objects' blocks and `TABLE`'s memory; the template's
other regions are static (`serial_static`), so the call keeps them.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverAsm.Model.Execute (WalkState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Hints (GPowHdr TableMem DlogTableAt inRange_off0)
open ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Execute.SegRun.Top.Leave (EntryPre)
open ProverX64V3Clmul.Execute.SegRun.Top.Prep (Leaf FrLim leaf_of leaf_rsp)
open ProverAsm.Commit.X64 (InRange.exists not_inRange_of_apart')

@[expose] public section

/-- **At a call's return, `walk::<Mem>` run from `x` to `stop`**: the leaf before the call wrote the
frame's ranges `lim` from memory `d`, the call went from `m1` to `m` (`Walked`). -/
def AfterWalk [Host] [LanesPin] (c : Ctx) (it : BitVec 64) (x : WalkState GPow)
    (es : List ProverAsm.Model.Trace.Emit) (stop : ProverAsm.Model.Execute.Stop) (σ : RtState)
    (bl own : List Region) (tb : Option GPowHdr) (lim : List (Nat × Nat × Nat)) (d : DataMem)
    (g : Nat → BitVec 64) (m : MachineData) : Prop :=
  BaseG c it g ∧ ∃ (m1 : MachineData) (σ' : RtState) (nb : List Region) (tb' : Option GPowHdr),
    Leaf c σ (bl ++ own) tb lim d m1.dmem ∧ Walked c x es stop σ σ' bl own nb tb tb' m1 m ∧
      PoolAt c σ tb (bl ++ own) m1.dmem

/-- The call's registers at a leaf: RSP `R - 8`, the result, the plan, the objects, the stop. -/
def WalkRegs (S : SState) : Prop :=
  S.reg .rsp = some (.ptr 0 0) ∧ S.reg .rdi = some (.ptr 0 1032) ∧ S.reg .rsi = some (.ptr 2 0) ∧
    S.reg .rdx = some (.ptr 3 0) ∧ S.reg .rcx = some (.ptr 4 0) ∧ S.reg .r8 = some (.ptr 5 0) ∧
    S.reg .r9 = some (.ptr 0 1752)

instance (S : SState) : Decidable (WalkRegs S) := by unfold WalkRegs; infer_instance

/-- **A call of `walk::<Mem>` from `x` to `stop`**, any runtime state, steps and memory: it returns with the contract's postcondition, or its run
stops in `Stp`. -/
def WalkFrom [Host] (c : Ctx) (x : WalkState GPow) (stop : ProverAsm.Model.Execute.Stop) (Stp : MachineState → Prop) : Prop :=
  ∀ σ es bl tb m, WalkMemPre c.K c.rt c.S σ c.plan c.prog x es stop bl tb m →
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      WalkMemPost c.K c.rt c.S σ c.plan c.prog x es stop bl m st.data) ∨ Stp st)
      ⟨m, Kraken.label! ProverX64V3Clmul.Execute.ExecuteMem.entryLabel⟩

/-- **`WalkFrom`, with `LanesPin.on` and after an error with the steps' `Vec` whole** (`LanesOnErr`). -/
def WalkFromPin [Host] [LanesPin] (c : Ctx) (x : WalkState GPow) (stop : ProverAsm.Model.Execute.Stop) (Stp : MachineState → Prop) : Prop :=
  ∀ σ es bl tb m, WalkMemPre c.K c.rt c.S σ c.plan c.prog x es stop bl tb m →
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      WalkMemPost c.K c.rt c.S σ c.plan c.prog x es stop bl m st.data ∧ (LanesPin.on → LanesOnErr st.data.dmem (reg m .rdi) (reg m .r8))) ∨ Stp st)
      ⟨m, Kraken.label! ProverX64V3Clmul.Execute.ExecuteMem.entryLabel⟩

/-- **At the entry of `walk::<Mem>`, called from `x` to `stop`**, with its precondition. `i`: the directive after the call. -/
def AtWalk [Host] (c : Ctx) (i : Nat) (x : WalkState GPow) (stop : ProverAsm.Model.Execute.Stop) (st : MachineState) : Prop :=
  st.pc = Kraken.label! ExecuteMem.entryLabel ∧ retOf st.data = Host.addrOf (c.k + i) ∧
    ∃ σ es bl tb, WalkMemPre c.K c.rt c.S σ c.plan c.prog x es stop bl tb st.data

/-- **The return `r` of the call of `walk::<Mem>` at `w`**, from the model's state `x` to `stop`: at the return address, with the stack back, and with the contract's postcondition for one runtime, the steps
and the blocks that its precondition at `w` has. It does not have what `WalkFromPin` also gives where `LanesPin.on` holds: `LanesOnErr` at the return. -/
def WalkBack [Host] (c : Ctx) (x : WalkState GPow) (stop : ProverAsm.Model.Execute.Stop) (w r : MachineState) : Prop :=
  r.pc = retOf w.data ∧ rspOf r.data = rspOf w.data + 8#64 ∧
    ∃ σ es bl tb, WalkMemPre c.K c.rt c.S σ c.plan c.prog x es stop bl tb w.data ∧ WalkMemPost c.K c.rt c.S σ c.plan c.prog x es stop bl w.data r.data

end

public section

variable [Host] {c : Ctx} {σ σ' : RtState} {bl own nb : List Region} {tb tb' : Option GPowHdr}
  {d d1 : DataMem} {x : WalkState GPow} {es : List ProverAsm.Model.Trace.Emit}
  {stop : ProverAsm.Model.Execute.Stop} {m m1 : MachineData}

/-! ## The template's read-only regions are static -/

/-- The plan's header is static. -/
theorem plan_static (hL : Layout c) (hso : Sofar c σ (bl ++ own) tb d)
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt d)) {i : Nat}
    (hi : i < 48) : St c σ bl tb d (c.pl + BitVec.ofNat 64 i) := by
  by_cases h8 : i < 8
  · have hin : InRange c.pl 8 (c.pl + BitVec.ofNat 64 i) := inRange_off0 h8
    obtain ⟨h1, h2, h3, h4⟩ := h.planHead _ hin
    refine ⟨⟨h1, h3⟩, h4, fun ⟨r, hr, hq⟩ ↦ ?_, (hso.image _ (.inr (.inr hin))).2.1⟩
    rcases List.mem_append.mp hr with hr | hr
    · exact out_of_not_wIdx hL (r := 2) (b := (c.pl, 48)) (by decide) rfl hi
        ⟨r, List.mem_cons_of_mem _ hr, hq⟩
    · exact h2 ⟨r, hr, hq⟩
  · obtain ⟨ph, hs, -⟩ := h.shared
    have hr := (c.K.shared_hdr _ _ _ _ _ hs).2 (i - 8) (by omega)
    have e : c.pl + 8#64 + BitVec.ofNat 64 (i - 8) = c.pl + BitVec.ofNat 64 i := by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc,
        ← BitVec.ofNat_add]
      congr 2
      omega
    exact reads_static h (e ▸ hr)

/-- A GOT slot is static. -/
theorem got_static (hso : Sofar c σ (bl ++ own) tb d)
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt d)) {l : Label}
    (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) :
    St c σ bl tb d (gotAddr l + BitVec.ofNat 64 i) := by
  refine ⟨⟨(hso.got.1 l hl).2.2 i hi, (hso.got.1 l hl).1.1 i hi⟩,
    hso.rtPre.2.2.2.2.2 l hl i hi, h.wGot l hl i hi, ?_⟩
  rintro (hq | ⟨g, e, y, hy, hq⟩)
  · exact h.table.1.2.2.2.1 l hl i hi hq
  · exact hso.got.2.1 y (table_live h.table.1 e hy) l hl i hi hq

/-- **The base regions but the writable ones are static.** -/
theorem serial_static (hL : Layout c) (hso : Sofar c σ (bl ++ own) tb d)
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt d))
    {r : Nat} {b : BitVec 64} {n : Nat} (hr : (baseRegions c)[r]? = some (b, n)) (hw : r ∉ wIdx) {i : Nat} (hi : i < n) :
    St c σ bl tb d (b + BitVec.ofNat 64 i) := by
  have hlt : r < 13 := (List.getElem?_eq_some_iff.mp hr).1
  have key : ∀ r < 13, r ∉ wIdx → r = 2 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨
      r = 12 := by decide
  have run : ∀ {a : BitVec 64}, (a, 16) ∈ ProverAsm.Statement.tableRegions runRoData → ∀ i < 16,
      St c σ bl tb d (a + BitVec.ofNat 64 i) := fun ha i hi ↦
    image_static h ⟨_, List.mem_append_left _ (List.mem_append_right _ ha), inRange_off0 hi⟩
  rcases key r hlt hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr)
  · exact plan_static hL hso h hi
  · exact got_static hso h (l := "malloc") (by decide) hi
  · exact got_static hso h (l := "free") (by decide) hi
  · exact got_static hso h (l := "calloc") (by decide) hi
  · exact got_static hso h (l := "bcmp") (by decide) hi
  · exact run List.mem_cons_self i hi
  · exact run (List.mem_cons_of_mem _ List.mem_cons_self) i hi
  · exact pool_static hso h (c.E.topoReads _ (c.virt d) c.threads h.pool i hi)

/-! ## The call -/

omit [Host] in
/-- A byte of a window of a region is in the window's range. -/
theorem inLim_win {E : Env} {k : Nat} {b : BitVec 64} {sz o n : Nat} {a : BitVec 64}
    (hr : E.regions[k]? = some (b, sz)) (hnw : NoWrap b sz) (hon : o + n ≤ sz)
    (h : InRange (b + BitVec.ofNat 64 o) n a) {lim : List (Nat × Nat × Nat)}
    (hm : (k, o, o + n) ∈ lim) : InLim E lim a := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) h
  unfold NoWrap at hnw
  have hlt : b.toNat + o < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by omega) _) hnw
  have e := toNat_add_ofNat b o hlt
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by
    rw [e, Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left hon _) hnw), e] at h
  refine ⟨_, hm, b, sz, hr, h.1, ?_⟩
  show a.toNat < b.toNat + (o + n)
  rw [← Nat.add_assoc]
  exact h.2

/-- **What `walk::<Mem>` writes past the template's writable windows is outer memory**: the objects'
blocks and `TABLE`'s memory. -/
theorem walk_out [LanesPin] (hL : Layout c)
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt m1.dmem))
    (hW : Walked c x es stop σ σ' bl own nb tb tb' m1 m) {a : BitVec 64}
    (ha : InRegions bl a ∨ TableMem tb' a) : Out c a := by
  have hso := hW.back.before
  have hso' := hW.back.after
  rintro ⟨w, hw, hin⟩
  have hl : ∀ b ∈ bl, b ∈ σ.live := fun b hb ↦ hso.live_of_lv (List.mem_append_left _ hb)
  rcases (List.mem_cons.mp hw : w = (c.R - 8#64, 2456) ∨ w ∈ objRegions c) with rfl | hw
  · have hs := hso.frame_stack hin
    rcases ha with ⟨b, hb, hq⟩ | hq | ⟨g, e, y, hy, hq⟩
    · exact (hso.live_safe (hl b hb) hq).2 hs
    · exact not_inRange_of_apart' h.table.2.1 h.table.1.2.1 hso.stack_noWrap hq hs
    · exact (hso'.live_safe (table_live hW.back.table e hy) hq).2 hs
  · rcases ha with ⟨b, hb, hq⟩ | hq
    · exact not_inRange_both (hso.objsLive w hw b (hl b hb)) (hL.objs_noWrap w hw)
        (hso.apart.2.2 b (hl b hb)).2.1 hin hq
    · exact (hso'.wOk a (.inr ⟨w, List.mem_append_left _ hw, hin⟩)).2.1 hq

/-- **The call's registers and `segments::run`'s precondition at the leaf before a call of `walk::<Mem>`.** -/
theorem leaf_call (hpre0 : EntryPre c) (hL : Layout c) {A : Cut2} {g : Nat → BitVec 64} {P : (Nat → BitVec 64) → MachineData → Prop} {st : MachineState}
    (hA : At2 c.k c.m0 frameSize (Out c) NoH A P g st c.rel) (hAr : ∀ r < 13, (A.regions g)[r]? = (baseRegions c)[r]?)
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt st.data.dmem)) (hso : Sofar c σ (bl ++ own) tb st.data.dmem) (hdf : st.data.df = false)
    {S : SState} {st1 : MachineState} (hm : Match (A.envAt c.k g st.data) S st1.data) (hregs : WalkRegs S) {lim0 : List (Nat × Nat × Nat)} (hw : writesWithin S lim0 = true)
    (hlim0 : FrLim lim0) :
    CallAt c st1.data ∧ SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt st1.data.dmem) := by
  have h0 : (A.regions g)[0]? = some (c.R - 8#64, 2456) := (hAr 0 (by decide)).trans rfl
  have hl := leaf_of hA h0 hso hm hw hlim0
  have hso1 := hl.sofar
  have h1 := h.leaf hpre0 hL (fun _ ↦ Iff.rfl) hso hl
  set E := A.envAt c.k g st.data
  have hEr : ∀ r < 13, E.regions[r]? = (baseRegions c)[r]? := hAr
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := hregs
  -- the call's registers
  have ev : ∀ {r : Reg64} {k o : Nat} {b : Region}, S.reg r = some (.ptr k ((o : Nat) : Int)) →
      k < 13 → (baseRegions c)[k]? = some b →
      reg st1.data r = b.1 + BitVec.ofNat 64 o := fun {_ _ o _} hr hk hb ↦
    (hm.regs _ _ hr).trans (eval_ptr ((hEr _ hk).trans hb) o)
  have hz : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := fun a ↦ BitVec.add_zero a
  have hc : CallAt c st1.data :=
    { rsp := leaf_rsp h0 hm s1
      rdi := (ev (o := 1032) s2 (by decide) rfl).trans (Merge.frame_add c 1024)
      rsi := (ev (o := 0) s3 (by decide) rfl).trans (hz _)
      rdx := (ev (o := 0) s4 (by decide) rfl).trans (hz _)
      rcx := (ev (o := 0) s5 (by decide) rfl).trans (hz _)
      r8 := (ev (o := 0) s6 (by decide) rfl).trans (hz _)
      r9 := (ev (o := 1752) s7 (by decide) rfl).trans (Merge.frame_add c 1744)
      df := hm.df.trans hdf }
  exact ⟨hc, h1⟩

/-- **The leaf before a call of `walk::<Mem>` is at the call** (`AtWalk`). The premises are among `walk_call`'s. -/
theorem at_walk (hpre0 : EntryPre c) (hL : Layout c) {A : Cut2} {i' : Nat} {g : Nat → BitVec 64} {P : (Nat → BitVec 64) → MachineData → Prop} {st : MachineState}
    (hA : At2 c.k c.m0 frameSize (Out c) NoH A P g st c.rel) (hAr : ∀ r < 13, (A.regions g)[r]? = (baseRegions c)[r]?)
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt st.data.dmem)) (hso : Sofar c σ (bl ++ own) tb st.data.dmem) (hdf : st.data.df = false)
    {S : SState} {st1 : MachineState} (hm : Match (A.envAt c.k g st.data) S st1.data) (hregs : WalkRegs S) {lim0 : List (Nat × Nat × Nat)} (hw : writesWithin S lim0 = true)
    (hlim0 : FrLim lim0) (hpc : Stop.Ok (A.envAt c.k g st.data) c.k st1 (.call ExecuteMem.entryLabel i')) (hstop : StopAtE st1.data.dmem (Ctx.R c + 1744#64) stop) :
    AtWalk c i' x stop st1 :=
  have ⟨hc, h1⟩ := leaf_call hpre0 hL hA hAr h hso hdf hm hregs hw hlim0
  ⟨hpc.1, hpc.2, _, _, _, _, walkPre_of hc h1 hstop h1.cnts⟩

/-- **`walk_call` with the return**: at the template `B` after the call the machine is also at the return of the call at `st1` (`WalkBack`). The premises are those of `walk_call`. -/
theorem walk_call_back [LanesPin] (hpre0 : EntryPre c) (hL : Layout c) {Stp : MachineState → Prop} (hwalk : WalkFromPin c x stop Stp)
    (htb0 : DlogTableAt c.σ0 c.m0.dmem c.tb0) {A B : Cut2} {i' ret' : Nat}
    {regs' : List (Reg64 × Sym)} {words' : List Write}
    (hBe : B = sc i' regs' words' (ret := ret')) {it : BitVec 64} {g : Nat → BitVec 64}
    (hg : BaseG c it g) {P : (Nat → BitVec 64) → MachineData → Prop} {st : MachineState}
    (hA : At2 c.k c.m0 frameSize (Out c) NoH A P g st c.rel)
    (hAr : ∀ r < 13, (A.regions g)[r]? = (baseRegions c)[r]?)
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt st.data.dmem))
    (hso : Sofar c σ (bl ++ own) tb st.data.dmem) (hown : ∀ b ∈ own, b ∉ bl)
    (hdf : st.data.df = false) {S : SState} {st1 : MachineState}
    (hm : Match (A.envAt c.k g st.data) S st1.data) (hregs : WalkRegs S)
    {lim0 : List (Nat × Nat × Nat)} (hw : writesWithin S lim0 = true) (hlim0 : FrLim lim0)
    (h64 : (lim0.all fun q ↦ decide (q.2.2 ≤ 72 ∨ 80 ≤ q.2.1)) = true) (hP : PoolAt c σ tb (bl ++ own) st.data.dmem)
    (hpc : Stop.Ok (A.envAt c.k g st.data) c.k st1 (.call ExecuteMem.entryLabel i'))
    (hstop : StopAtE st1.data.dmem (Ctx.R c + 1744#64) stop)
    (hwin : ∀ r b n, 13 ≤ r → (A.regions g)[r]? = some (b, n) → ∀ j < n,
      St c σ bl tb st1.data.dmem (b + BitVec.ofNat 64 j))
    {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {lim : List (Nat × Nat × Nat)}
    (hσ : (σs.all fun q ↦ decide (45 ≤ q.1)) = true)
    (hex : ((exOf res resM).all fun j ↦ decide (45 ≤ j)) = true)
    (hok : callOk2 σs res resM A B 13 S lim
      [(0, 1032, 1136), (3, 0, 768), (4, 0, 288), (5, 0, 24)] [] = true)
    (hcv : (A.dirty ++ lim ++ [(0, 1032, 1136), (3, 0, 768), (4, 0, 288), (5, 0, 24)]).all
      (covered σs (exOf res resM) A B) = true) :
    Eventually (step1 Host.exe) (fun st2 ↦ (At2 c.k c.m0 frameSize (Out c) NoH B
      (AfterWalk c it x es stop σ bl own tb lim0 st.data.dmem)
      (gC σs res resM (A.envAt c.k g st.data) st2.data) st2 c.rel ∧ WalkBack c x stop st1 st2) ∨ Stp st2) st1 := by
  have h0 : (A.regions g)[0]? = some (c.R - 8#64, 2456) := (hAr 0 (by decide)).trans rfl
  have hl := leaf_of hA h0 hso hm hw hlim0
  have hso1 := hl.sofar
  set E := A.envAt c.k g st.data
  have hEr : ∀ r < 13, E.regions[r]? = (baseRegions c)[r]? := hAr
  have hz : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := fun a ↦ BitVec.add_zero a
  obtain ⟨hc, h1⟩ := leaf_call hpre0 hL hA hAr h hso hdf hm hregs hw hlim0
  have hpre := walkPre_of hc h1 hstop h1.cnts
  have hi : B.i = i' := by rw [hBe]; rfl
  have key : Eventually (step1 Host.exe) (fun st2 ↦ At2 c.k c.m0 frameSize (Out c) NoH B
      (fun g m ↦ AfterWalk c it x es stop σ bl own tb lim0 st.data.dmem g m ∧ WalkMemPost c.K c.rt c.S σ c.plan c.prog x es stop bl st1.data m)
      (gC σs res resM (A.envAt c.k g st.data) st2.data) st2 c.rel ∨ Stp st2) st1 := by
    refine At2.callS (Stp := Stp) (B := B) (H' := NoH)
      (P' := fun g m ↦ AfterWalk c it x es stop σ bl own tb lim0 st.data.dmem g m ∧ WalkMemPost c.K c.rt c.S σ c.plan c.prog x es stop bl st1.data m)
      (Qc := fun m m' ↦ WalkMemPost c.K c.rt c.S σ c.plan c.prog x es stop bl m m' ∧ (LanesPin.on → LanesOnErr m'.dmem (reg m .rdi) (reg m .r8))) hA hm hpc
      (hwalk σ es bl tb) hpre hi (σ := σs) (res := res) (resM := resM)
      (p := 13) (lim := lim) (cp := [])
      (Rc := fun a ↦ σ.own a ∨ scratch st1.data (c.S + walkFrame) a ∨
        (InRegions bl a ∨ ∃ tb', TableMem tb' a ∧ Out c a ∧ ¬ St c σ bl tb st1.data.dmem a) ∨
        (st1.data.dmem.get? a).isNone) hok fun st2 hpost ↦ ?_
    obtain ⟨σ', nb, tb', hW⟩ := walk_back hpre0 hL hc htb0 h1 hso1 hown hpost.1 hpost.2
    set g' := gC σs res resM E st2.data with hg'd
    have hgl : ∀ j < 45, g' j = g j := fun j hj ↦ by
      rw [hg'd, gC_gok σs res resM E st2.data j (Bool.eq_false_iff.mpr fun hc' ↦ by
        have := List.all_eq_true.mp hex j (by simpa using hc')
        simp only [decide_eq_true_eq] at this
        omega)]
      unfold sv
      have : σs.lookup j = none := by
        rw [List.lookup_eq_none_iff]
        intro q hq
        have := List.all_eq_true.mp hσ q hq
        simp only [decide_eq_true_eq] at this
        simp only [bne_iff_ne, ne_eq]
        omega
      rw [this]
      rfl
    have hg' : BaseG c it g' := Merge.baseG_of_low hg hgl
    have hRB : ∀ r < 13, (B.envAt c.k g' st2.data).regions[r]? = (baseRegions c)[r]? := fun r _ ↦ by
      show (B.regions g')[r]? = _
      rw [hBe, hg'.regions i' regs' words' [] [] [] [] [] ret' [] [] [], List.map_nil, List.append_nil]
    have hlen : B.rs.length ≤ 13 := by rw [hBe]; exact Nat.le_refl _
    have hOut : ∀ a, InRegions bl a ∨ TableMem tb' a → Out c a := fun a ha ↦ walk_out hL h1 hW ha
    have hnot : ∀ a, St c σ bl tb st1.data.dmem a → ¬ (InRegions bl a ∨ TableMem tb' a) :=
      fun a hs ha ↦ ha.elim (fun ⟨b, hb, hq⟩ ↦ hs.2.2.1 ⟨b, List.mem_append_right _ hb, hq⟩)
        (hW.back.static hs).2.1.2.2.2
    -- the call's effect, `TABLE`'s memory at the table it leaves
    have hmapped : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) →
        ∀ j < n, (st1.data.dmem.get? (b + BitVec.ofNat 64 j)).isSome :=
      fun r b n hr j hj ↦ hl.kept _ (hA.wf.mapped r b n hr j hj)
    have hro : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) → r ∉ wIdx →
        ∀ j < n, St c σ bl tb st1.data.dmem (b + BitVec.ofNat 64 j) := fun r b n hr hw j hj ↦ by
      by_cases h13 : r < 13
      · exact serial_static hL hso1 h1 ((hEr r h13).symm.trans hr) hw hj
      · exact hwin r b n (by omega) hr j hj
    have hap : ∀ (r : Nat) (b : BitVec 64) (n : Nat), E.regions[r]? = some (b, n) → ∀ j < n,
        ¬ (σ.own (b + BitVec.ofNat 64 j) ∨ scratch st1.data (c.S + walkFrame) (b + BitVec.ofNat 64 j) ∨
          (InRegions bl (b + BitVec.ofNat 64 j) ∨ ∃ tb', TableMem tb' (b + BitVec.ofNat 64 j) ∧
            Out c (b + BitVec.ofNat 64 j) ∧
            ¬ St c σ bl tb st1.data.dmem (b + BitVec.ofNat 64 j))) := fun r b n hr j hj ha ↦ by
      by_cases hw : r ∈ wIdx
      · refine not_out_of_wIdx hw ((hEr r (wIdx_lt r hw)).symm.trans hr) hj ?_
        rcases ha with ha | ha | ha | ⟨_, -, ha, -⟩
        · exact hso1.out_of_own ha
        · exact hso1.out_of_calleeScratch hL hc.rsp ha
        · exact hOut _ (.inl ha)
        · exact ha
      · have hs := hro r b n hr hw j hj
        rcases ha with ha | ha | ⟨y, hy, hq⟩ | ⟨_, -, -, ha⟩
        · exact hs.1.1 ha
        · exact hs.2.1 (scratchRet_of_scratch (scratch_callee hc.rsp ha))
        · exact hs.2.2.1 ⟨y, List.mem_append_right _ hy, hq⟩
        · exact ha hs
    refine ⟨CallEff.of_rt_give
        (Gx := fun a ↦ InRegions bl a ∨ ∃ tb', TableMem tb' a ∧ Out c a ∧ ¬ St c σ bl tb st1.data.dmem a)
        hW.rt hso1.keptRel (fun _ ↦ hso1.own_rel) (fun _ ha ↦ .inl ha.2)
        (fun a ha ↦ .inl (hso1.out_of_calleeScratch hL hc.rsp ha)) (fun a ha ↦ ?_)
        (fun a ha ↦ .inl (ha.elim (fun ha ↦ hOut a (.inl ha)) fun ⟨_, _, ha, _⟩ ↦ ha))
        (fun a ha ↦ ⟨.inl ha, have ⟨_, hb, hin⟩ := ha; hso1.lv_rel hL (List.mem_append_left _ hb) hin⟩) hmapped hap,
      (fun q hq ↦ by cases hq), fresh2_none hlen, (fun q hq ↦ by rw [hBe] at hq; cases hq),
      fun q hq ↦ ?_, fun a ha ↦ ?_, ⟨hg', st1.data, σ', nb, tb', hl, hW, hP.leaf hL hso hl h64⟩, hpost.1⟩
    · -- what the walk writes
      rcases ha with ⟨r, hr, hin⟩ | ha
      · rcases List.mem_append.mp hr with hr | hr
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          have hnw : ∀ {k : Nat} {b : Region}, (baseRegions c)[k]? = some b → NoWrap b.1 b.2 :=
            fun hb ↦ hL.noWrap _ (List.mem_of_getElem? hb)
          rcases hr with rfl | rfl | rfl | rfl
          · rw [hc.rdi, ← Merge.frame_add c 1024] at hin
            exact .inl (inLim_win (k := 0) (o := 1032) (n := 104) h0 (hnw (k := 0) rfl)
              (show 1032 + 104 ≤ 2456 by decide)
              hin (by decide))
          · rw [hc.rdx, ← hz c.ma] at hin
            exact .inl (inLim_win (k := 3) (o := 0) (n := 768) ((hEr 3 (by decide)).trans rfl)
              (hnw (k := 3) rfl) (show 0 + 768 ≤ 768 by decide) hin (by decide))
          · rw [hc.rcx, ← hz c.ra] at hin
            exact .inl (inLim_win (k := 4) (o := 0) (n := 288) ((hEr 4 (by decide)).trans rfl)
              (hnw (k := 4) rfl) (show 0 + 288 ≤ 288 by decide) hin (by decide))
          · rw [hc.r8, ← hz c.la] at hin
            exact .inl (inLim_win (k := 5) (o := 0) (n := 24) ((hEr 5 (by decide)).trans rfl)
              (hnw (k := 5) rfl) (show 0 + 24 ≤ 24 by decide) hin (by decide))
        · exact .inr (.inl ⟨r, hr, hin⟩)
      · exact .inr (.inr ⟨tb', ha, hOut a (.inr ha), fun hs ↦ hnot a hs (.inr ha)⟩)
    · -- the bounds: the spills' and the constants' alignment
      have hq' : q ∈ spillAligned ++ [] := by rw [hBe] at hq; exact hq
      rw [List.append_nil] at hq'
      exact spill_ok hg' hL ((hRB 0 (by decide)).trans rfl) ((hRB 10 (by decide)).trans rfl)
        ((hRB 11 (by decide)).trans rfl) q hq'
    · -- the frame
      exact (covered_cov (H := fun _ ↦ False) (H' := fun _ ↦ False) (gC_gok _ _ _ _ _) hcv
        (fun _ h ↦ h) a ha).elim .inl fun h ↦ .inr (.inl h)
  refine key.mono fun st2 h ↦ h.imp_left fun h ↦ ⟨{ h with p := h.p.1 }, ?_, ?_, σ, es, bl, tb, hpre, h.p.2⟩
  · rw [h.pc, hi]
    exact hpc.2.symm
  · rw [(sc_at h hBe).1.2, hc.rsp]
    exact (BitVec.sub_add_cancel _ _).symm

/-- **A call of `walk::<Mem>` between two templates**: from the leaf `S` (its machine `st1`) of a walk
at the template `A`, whose regions are the base's and windows static at the call (`hwin`), with the
call's registers (`hregs`) and the stop in the frame (`hstop`), to the template `B`, which has no
window, with `AfterWalk`, or the run stops. -/
theorem walk_call [LanesPin] (hpre0 : EntryPre c) (hL : Layout c) {Stp : MachineState → Prop} (hwalk : WalkFromPin c x stop Stp)
    (htb0 : DlogTableAt c.σ0 c.m0.dmem c.tb0) {A B : Cut2} {i' ret' : Nat}
    {regs' : List (Reg64 × Sym)} {words' : List Write}
    (hBe : B = sc i' regs' words' (ret := ret')) {it : BitVec 64} {g : Nat → BitVec 64}
    (hg : BaseG c it g) {P : (Nat → BitVec 64) → MachineData → Prop} {st : MachineState}
    (hA : At2 c.k c.m0 frameSize (Out c) NoH A P g st c.rel)
    (hAr : ∀ r < 13, (A.regions g)[r]? = (baseRegions c)[r]?)
    (h : SegRunPre c.K c.E c.rt c.S σ c.plan c.prog c.threads x es bl tb (c.virt st.data.dmem))
    (hso : Sofar c σ (bl ++ own) tb st.data.dmem) (hown : ∀ b ∈ own, b ∉ bl)
    (hdf : st.data.df = false) {S : SState} {st1 : MachineState}
    (hm : Match (A.envAt c.k g st.data) S st1.data) (hregs : WalkRegs S)
    {lim0 : List (Nat × Nat × Nat)} (hw : writesWithin S lim0 = true) (hlim0 : FrLim lim0)
    (h64 : (lim0.all fun q ↦ decide (q.2.2 ≤ 72 ∨ 80 ≤ q.2.1)) = true) (hP : PoolAt c σ tb (bl ++ own) st.data.dmem)
    (hpc : Stop.Ok (A.envAt c.k g st.data) c.k st1 (.call ExecuteMem.entryLabel i'))
    (hstop : StopAtE st1.data.dmem (Ctx.R c + 1744#64) stop)
    (hwin : ∀ r b n, 13 ≤ r → (A.regions g)[r]? = some (b, n) → ∀ j < n,
      St c σ bl tb st1.data.dmem (b + BitVec.ofNat 64 j))
    {σs : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)}
    {lim : List (Nat × Nat × Nat)}
    (hσ : (σs.all fun q ↦ decide (45 ≤ q.1)) = true)
    (hex : ((exOf res resM).all fun j ↦ decide (45 ≤ j)) = true)
    (hok : callOk2 σs res resM A B 13 S lim
      [(0, 1032, 1136), (3, 0, 768), (4, 0, 288), (5, 0, 24)] [] = true)
    (hcv : (A.dirty ++ lim ++ [(0, 1032, 1136), (3, 0, 768), (4, 0, 288), (5, 0, 24)]).all
      (covered σs (exOf res resM) A B) = true) :
    Eventually (step1 Host.exe) (fun st2 ↦ At2 c.k c.m0 frameSize (Out c) NoH B
      (AfterWalk c it x es stop σ bl own tb lim0 st.data.dmem)
      (gC σs res resM (A.envAt c.k g st.data) st2.data) st2 c.rel ∨ Stp st2) st1 :=
  (walk_call_back hpre0 hL hwalk htb0 hBe hg hA hAr h hso hown hdf hm hregs hw hlim0 h64 hP hpc hstop hwin hσ hex hok hcv).mono fun _ h ↦ h.imp_left And.left

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial
