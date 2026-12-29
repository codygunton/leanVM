module

public import ProverX64V3Clmul.Runtime.AllocAbort
public import ProverX64V3Clmul.Shim.Spec
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LinksTpl

/-!
# `merge`'s links in `segments::run` (x86-64): a template from the machine's registers

- `gh`: the ghosts of a links' template read from the machine: the iterator's registers (`70` to `72`), the
  item's key (`80`), other values from a list;
- `at_lk0`, `at_lk1`: `at_lk` for a template without a window and with one;
- `Cur`: the regions of the template's environment; `Match.toR`, `Match.toR8`: RSP after a leaf;
- `lkregs`: the tactic that finds each register's ghost;
- `run_spec`, `run_stop`: a call by its contract;
- `Vec2`: a vector register's two lanes.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open ProverX64V3Clmul.Runtime (AllocAbort SpecOrAbort)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

open ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.Hints (GPowHdr)

open ProverX64V3Clmul.Execute.ExecOnce.MemDrop (align16)

/-- Each register of a links' template holds its ghost: the register's own value, or the table's from a
hypothesis. -/
macro "lkregs" : tactic => `(tactic| (
  simp only [mlRegs, insRegs, copyRegs, itemRegs, iterRegs, List.cons_append, List.nil_append, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true]
  repeat' apply And.intro
  all_goals first
    | exact ⟨90, rfl, lkG_90.trans (Eq.symm (by assumption))⟩
    | exact ⟨91, rfl, lkG_91.trans (Eq.symm (by assumption))⟩
    | exact ⟨70, rfl, lkG_e (by decide)⟩
    | exact ⟨71, rfl, lkG_e (by decide)⟩
    | exact ⟨72, rfl, lkG_e (by decide)⟩
    | exact ⟨73, rfl, lkG_e (by decide)⟩
    | exact ⟨74, rfl, lkG_e (by decide)⟩
    | exact ⟨75, rfl, lkG_e (by decide)⟩
    | exact ⟨76, rfl, lkG_e (by decide)⟩
    | exact ⟨77, rfl, lkG_e (by decide)⟩
    | exact ⟨78, rfl, lkG_e (by decide)⟩
    | exact ⟨79, rfl, lkG_e (by decide)⟩
    | exact ⟨80, rfl, lkG_e (by decide)⟩
    | exact ⟨82, rfl, lkG_e (by decide)⟩
    | exact ⟨83, rfl, lkG_e (by decide)⟩
    | exact ⟨84, rfl, lkG_e (by decide)⟩
    | exact ⟨85, rfl, lkG_e (by decide)⟩))

@[expose] public section

/-- **The ghosts read from the machine**: the iterator's registers, the key, else `l`'s. -/
def gh (m : MachineData) (l : List (Nat × BitVec 64)) (k : Nat) : BitVec 64 :=
  match l.lookup k with
  | some v => v
  | none => if k = 70 then m.regs.get64 .r12 else if k = 71 then m.regs.get64 .rbx
    else if k = 72 then m.regs.get64 .r15 else m.regs.get64 .r14

/-- **The regions of a links' template** `C` with the windows `rs`, output `j` at `o`. -/
structure Cur [Host] (c : Ctx) (C : Cut2) (rs : List (Nat × Nat)) (o : BitVec 64) (g : Nat → BitVec 64)
    (m : MachineData) : Prop where
  wf : (C.envAt c.k g m).WFRo
  regs : C.regions g = Top.baseRegions c ++ ((o, 584) :: (gotAddr "memcpy", 8) :: (addrOf stepLabel, 16) ::
    rs.map fun q ↦ (g q.1, q.2))

/-- The two lanes of a vector register, zero above. -/
def Vec2 (x : BitVec 512) (a b : BitVec 64) : Prop :=
  ∀ j, 64 * j < 512 → lane64 x j = if j = 0 then a else if j = 1 then b else 0#64

end

public section

section

variable [Kraken.Labels] {E : Env}

theorem Vec2.of_match {S : SState} {m : MachineData} (hm : Match E S m) {r : RegMm} {a b : Sym}
    (h : S.vreg r = some [a, b]) : Vec2 (m.zmms.get512 r) (a.eval E) (b.eval E) := fun j hj ↦ by
  rw [hm.vregs r _ h j hj]
  match j with
  | 0 => rfl
  | 1 => rfl
  | j + 2 => rfl

theorem Vec2.vecOk {x : BitVec 512} {a b : BitVec 64} (h : Vec2 x a b) {i k : Nat} (hi : E.vars i = a)
    (hk : E.vars k = b) : VecOk E [.var i, .var k] x := fun j hj ↦ by
  rw [h j hj]
  match j with
  | 0 => exact hi.symm
  | 1 => exact hk.symm
  | j + 2 => rfl

end

section

variable [Host] {c : Ctx} {C : Cut2} {rs : List (Nat × Nat)} {o : BitVec 64} {g : Nat → BitVec 64}
  {m m' : MachineData} {S : SState}

/-- A region's base. -/
theorem Cur.base (h : Cur c C rs o g m) {r n : Nat} {b : BitVec 64}
    (hr : (Top.baseRegions c ++ ((o, 584) :: (gotAddr "memcpy", 8) :: (addrOf stepLabel, 16) ::
      rs.map fun q ↦ (g q.1, q.2)))[r]? = some (b, n)) : (C.envAt c.k g m).base r = b :=
  Env.base_eq (n := n) (show (C.regions g)[r]? = _ by rw [h.regs]; exact hr)

theorem Cur.region (h : Cur c C rs o g m) {r n : Nat} {b : BitVec 64}
    (hr : (Top.baseRegions c ++ ((o, 584) :: (gotAddr "memcpy", 8) :: (addrOf stepLabel, 16) ::
      rs.map fun q ↦ (g q.1, q.2)))[r]? = some (b, n)) : (C.envAt c.k g m).regions[r]? = some (b, n) :=
  show (C.regions g)[r]? = _ by rw [h.regs]; exact hr

theorem Cur.b0 (h : Cur c C rs o g m) : (C.envAt c.k g m).base 0 = c.R - 8#64 := h.base (n := 2456) rfl

theorem Cur.b3 (h : Cur c C rs o g m) : (C.envAt c.k g m).base 3 = c.ma := h.base (n := 768) rfl

theorem Cur.b13 (h : Cur c C rs o g m) : (C.envAt c.k g m).base 13 = o := h.base (n := 584) rfl

theorem Cur.b15 (h : Cur c C rs o g m) : (C.envAt c.k g m).base 15 = addrOf stepLabel := h.base (n := 16) rfl

/-- RSP after a leaf without a call. -/
theorem Cur.rsp (h : Cur c C rs o g m) (hm : Match (C.envAt c.k g m) S m')
    (hS : S.reg .rsp = some (.ptr 0 8)) : rspOf m' = c.R := by
  show m'.regs.get64 .rsp = _
  rw [hm.regs .rsp _ hS]
  show (C.envAt c.k g m).base 0 + BitVec.ofInt 64 8 = _
  rw [h.b0, show BitVec.ofInt 64 (8 : Int) = 8#64 from rfl, BitVec.sub_add_cancel]

/-- RSP after a leaf at a call. -/
theorem Cur.rspCall (h : Cur c C rs o g m) (hm : Match (C.envAt c.k g m) S m')
    (hS : S.reg .rsp = some (.ptr 0 0)) : rspOf m' = c.R - 8#64 := by
  show m'.regs.get64 .rsp = _
  rw [hm.regs .rsp _ hS]
  show (C.envAt c.k g m).base 0 + BitVec.ofInt 64 0 = _
  rw [h.b0, show BitVec.ofInt 64 (0 : Int) = 0#64 from rfl, BitVec.add_zero]

/-- A leaf at a call writes only the return address. -/
theorem Cur.retWrite (h : Cur c C rs o g m) (hm : Match (C.envAt c.k g m) S m')
    (hS : S.mem = [⟨0, 0, 8, .retAddr⟩]) :
    Kept m.dmem m'.dmem ∧ SameOutside m.dmem m'.dmem (InRange (c.R - 8#64) 8) := by
  have hr : (C.envAt c.k g m).regions[0]? = some (c.R - 8#64, 2456) := h.region rfl
  have hnw := h.wf.noWrap 0 _ _ hr
  refine ⟨hm.kept_ro h.wf, fun p hp ↦ hm.sameOutside_ro h.wf p ?_⟩
  rintro ⟨w, hw, b, n, hb, h1, h2⟩
  rw [hS, List.mem_singleton] at hw
  subst hw
  obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (hb.symm.trans hr))
  dsimp only at h1 h2
  exact hp ((ProverX64V3Clmul.Runtime.inRange_iff (by omega)).2 ⟨by omega, by omega⟩)

end

variable [Host] {c : Ctx} {i : Nat} {σ : RtState} {lv : List Region} {tb : Option GPowHdr} {it o ctrl : BitVec 64}
  {m : Nat} {st : MachineState}

/-- **A call by its contract**, from the callee's entry. -/
theorem run_spec {e : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (hs : Spec e P Q)
    {st : MachineState} (hpc : st.pc = e) (hP : P st.data) {R : MachineState → Prop}
    (k : ∀ st', st'.pc = retOf st.data → rspOf st'.data = rspOf st.data + 8#64 → Q st.data st'.data →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨m, pc⟩ := st
  subst hpc
  exact (hs m hP).bind fun st' ⟨h1, h2, h3⟩ ↦ k st' h1 h2 h3

/-- A call that may stop, by its contract. -/
theorem run_stop {e : Int64} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (hs : SpecOrAbort e P Q)
    {st : MachineState} (hpc : st.pc = e) (hP : P st.data) {R : MachineState → Prop} (kS : ∀ st', AllocAbort st' → R st')
    (k : ∀ st', st'.pc = retOf st.data → rspOf st'.data = rspOf st.data + 8#64 → Q st.data st'.data →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨m, pc⟩ := st
  subst hpc
  exact (hs m hP).bind fun st' h ↦ h.elim (fun ⟨h1, h2, h3⟩ ↦ k st' h1 h2 h3) fun h ↦ .done _ (kS st' h)

/-- The regions of a links' template at its ghosts. -/
theorem lk_regions {g : Nat → BitVec 64} (hg : BaseG c it g) {regs : List (Reg64 × Sym)} {rs : List (Nat × Nat)}
    {al : List (Sym × Nat × Int)} {ro : List Nat} {bnds : List (Sym × Nat)} {vregs : List (RegMm × List Sym)}
    {labs : List (Label × Nat)} {dirty : List (Nat × Nat × Nat)} {ret : Nat} (h45 : g 45 = o)
    (h95 : g 95 = gotAddr "memcpy") (h96 : g 96 = addrOf stepLabel) :
    (lk i regs rs al ro bnds vregs labs dirty ret).regions g = Top.baseRegions c ++ ((o, 584) ::
      (gotAddr "memcpy", 8) :: (addrOf stepLabel, 16) :: rs.map fun q ↦ (g q.1, q.2)) := by
  have h := regions_of hg (C := lk i regs rs al ro bnds vregs labs dirty ret)
    (rest := [outR, (95, 8), (96, 16)] ++ rs) rfl
  rw [h, List.map_append]
  show _ ++ ([(g 45, 584), (g 95, 8), (g 96, 16)] ++ _) = _
  rw [h45, h95, h96]
  rfl

/-- **A template with one window** `sz` bytes at the ghost `46`, the alias `s` at it plus `off`; read-only
(`ro`) or one that may be written. -/
theorem at_lk1 (hL : Layout c) (hm64 : m < 2 ^ 64) (F : LkFacts c i σ lv tb it o ctrl m st)
    (l : List (Nat × BitVec 64)) {C : Cut2} {regs : List (Reg64 × Sym)} {sz : Nat} {s : Sym} {off : Int}
    {ro : List Nat} {bnds : List (Sym × Nat)} {vregs : List (RegMm × List Sym)}
    {dirty : List (Nat × Nat × Nat)} {ret : Nat}
    (hC : C = lk i regs [(46, sz)] [(s, 16, off)] ro bnds vregs [] dirty ret)
    (hregs : ∀ p ∈ regs, ∃ k, p.2 = .var k ∧
      lkG c it st.data.dmem o ctrl m (gh st.data l) k = st.data.regs.get64 p.1)
    (hvr : ∀ p ∈ vregs, ∀ E : Env, E.vars = lkG c it st.data.dmem o ctrl m (gh st.data l) →
      VecOk E p.2 (st.data.zmms.get512 p.1))
    (hs : ∀ E : Env, E.vars = lkG c it st.data.dmem o ctrl m (gh st.data l) →
      s.eval E = gh st.data l 46 + BitVec.ofInt 64 off)
    (hw : WinOk c st.data.dmem o (gh st.data l 46) sz)
    (hw' : 16 ∉ ro → WinL c st.data.dmem o (gh st.data l 46) sz)
    (hb : ∀ q ∈ bnds, q = alignFact 16 16 ∧ (gh st.data l 46).toNat % 16 = 0) :
    At2 c.k c.m0 Serial.frameSize (Out c) NoH C (fun _ _ ↦ True)
      (lkG c it st.data.dmem o ctrl m (gh st.data l)) st c.rel ∧
    Cur c C [(46, sz)] o (lkG c it st.data.dmem o ctrl m (gh st.data l)) st.data := by
  set g := lkG c it st.data.dmem o ctrl m (gh st.data l) with hgd
  have hg : BaseG c it g := baseG_baseGhosts c it _
  have g46 : g 46 = gh st.data l 46 := lkG_e (by decide)
  have hR := lk_regions (o := o) (i := i) hg (regs := regs) (rs := [(46, sz)]) (al := [(s, 16, off)]) (ro := ro)
    (bnds := bnds) (vregs := vregs) (labs := []) (dirty := dirty) (ret := ret) lkG_45 lkG_95 lkG_96
  subst hC
  have hb16 : ((lk i regs [(46, sz)] [(s, 16, off)] ro bnds vregs [] dirty ret).envAt c.k g st.data).base 16 =
      gh st.data l 46 :=
    (Env.base_eq (n := sz) (show ((lk i regs [(46, sz)] [(s, 16, off)] ro bnds vregs [] dirty ret).regions g)[16]? =
      some (g 46, sz) by rw [hR]; rfl)).trans g46
  have hA := (at_lk hL hm64 F (gh st.data l) (C := lk i regs [(46, sz)] [(s, 16, off)] ro bnds vregs [] dirty ret)
    (P := fun _ _ ↦ True) rfl (fun q hq ↦ by rw [List.mem_singleton.mp hq]; exact .inl rfl)
    (fun p hp ↦ by
      obtain ⟨k, hk, h⟩ := hregs p hp
      rw [hk]
      exact h.symm)
    (fun q hq ↦ by
      obtain rfl := List.mem_singleton.mp hq
      exact (hs _ rfl).trans (congrArg (· + BitVec.ofInt 64 off) hb16.symm))
    (fun p hp ↦ hvr p hp _ rfl)
    (fun q hq ↦ by
      obtain ⟨rfl, h⟩ := hb q hq
      exact align16 (by rw [hb16]; exact h))
    (fun q hq ↦ absurd hq List.not_mem_nil)
    (fun x q hq ↦ by
      match x, hq with
      | 0, hq =>
        obtain rfl := Option.some.inj hq
        exact ⟨hw, hw'⟩)
    (fun x x' q q' hne hq hq' _ ↦ by
      have h1 := (List.getElem?_eq_some_iff.mp hq).1
      have h2 := (List.getElem?_eq_some_iff.mp hq').1
      simp only [List.length_singleton] at h1 h2
      omega) trivial).2
  exact ⟨hA, hA.wf, hR⟩

/-- **A template without a window.** -/
theorem at_lk0 (hL : Layout c) (hm64 : m < 2 ^ 64) (F : LkFacts c i σ lv tb it o ctrl m st)
    (l : List (Nat × BitVec 64)) {C : Cut2} {regs : List (Reg64 × Sym)} {ret : Nat}
    (hC : C = lk i regs (ret := ret))
    (hregs : ∀ p ∈ regs, ∃ k, p.2 = .var k ∧
      lkG c it st.data.dmem o ctrl m (gh st.data l) k = st.data.regs.get64 p.1) :
    At2 c.k c.m0 Serial.frameSize (Out c) NoH C (fun _ _ ↦ True)
      (lkG c it st.data.dmem o ctrl m (gh st.data l)) st c.rel ∧
    Cur c C [] o (lkG c it st.data.dmem o ctrl m (gh st.data l)) st.data := by
  have hR := lk_regions (o := o) (i := i) (baseG_baseGhosts c it (lkOwn st.data.dmem o c.ma ctrl m (gh st.data l)))
    (regs := regs) (rs := []) (al := []) (ro := []) (bnds := []) (vregs := []) (labs := []) (dirty := [])
    (ret := ret) lkG_45 lkG_95 lkG_96
  subst hC
  have hA := (at_lk hL hm64 F (gh st.data l) (C := lk i regs (ret := ret)) (P := fun _ _ ↦ True) rfl
    (fun q hq ↦ absurd hq List.not_mem_nil)
    (fun p hp ↦ by
      obtain ⟨k, hk, h⟩ := hregs p hp
      rw [hk]
      exact h.symm)
    (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
    (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
    (fun x q hq ↦ by simp at hq) (fun x x' q q' _ hq ↦ by simp at hq) trivial).2
  exact ⟨hA, hA.wf, hR⟩

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
