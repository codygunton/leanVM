module

public import ProverX64V3Clmul.Ntt.Transform.MdRepl
import ProverX64V3Clmul.Ntt.Transform.MdVals
import ProverAsm.Contract.Commit.BlockLog
import all ProverX64V3Clmul.Ntt.Transform.MdWalks
import ProverAsm.Commit.X64.Twiddle
import ProverAsm.Heavy

/-!
# `transform`: a leaf at a cut from 820 on, and what the code reads there

- `Call.midEdge`: a walk's leaf at a cut, with the record, the rows and the facts.
- `Call.s820r`, `Call.s841`: both ways into 842. `Call.at842v`: the cut there with ZMM0 as it is.
- `mid_header`, `mid_topo`, `mid_arg`: the window's header, `TOPOLOGY`'s counts and the stack argument, the sink's
  vtable, are the entry's.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

set_option Elab.async false

@[expose] public section

/-- A leaf's edge from `A` to `B` under `σ`: the check and the frame's. -/
def MidOk (σ : List (Nat × Sym)) (A B : Cut2) (S : SState) : Prop :=
  edgeOk2 σ A B 8 S dirtyM = true ∧ (A.dirty ++ dirtyM).all (covered σ [] A B) = true

/-- The ghosts of the plan's facts. -/
def midGhosts : List Nat := [17, 19, 21, 26, 27, 29, 30, 81]

/-- **MdWalks' footprint**: the entry's regions and `IN_TASK`'s byte. -/
def Call.mdU [Host] (c : Call) (it q : BitVec 64) : Prop := InRegions c.regs q ∨ InRange it 1 q

end

public section

section
variable [Host] {k : Nat} {c : Call} {it : BitVec 64} {σ : RtState} {ls : Nat → BitVec 64 × Nat}

/-- The bytes that a walk from 820 on writes. -/
theorem Call.ws_of_lim {A : Cut2} (hAr : A.rs = gaRs) {g : Nat → BitVec 64} {d : MachineData}
    (h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz) (h8 : g 8 = reg c.m0 .r8) (h81 : g 81 = it) {a : BitVec 64}
    (ha : InLim (A.envAt k g d) dirtyM a) : c.WS it a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := ha
  have r0 : (A.envAt k g d).regions[0]? = some (g 17, fsz + 8) := regions_at (by rw [hAr]; rfl)
  have r3 : (A.envAt k g d).regions[3]? = some (g 8, 32) := regions_at (by rw [hAr]; rfl)
  have r7 : (A.envAt k g d).regions[7]? = some (g 81, 1) := regions_at (by rw [hAr]; rfl)
  simp only [dirtyM, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · have hb' : some (g 17, fsz + 8) = some (b, sz) := r0.symm.trans hb
    cases hb'
    rw [h17] at h1 h2
    exact Or.inl (inR (Nat.le_trans (Nat.le_add_right _ _) h1) h2)
  · have hb' : some (g 8, 32) = some (b, sz) := r3.symm.trans hb
    cases hb'
    rw [h8] at h1 h2
    exact Or.inr (Or.inl (inR (Nat.le_trans (Nat.le_add_right _ _) h1) h2))
  · have hb' : some (g 81, 1) = some (b, sz) := r7.symm.trans hb
    cases hb'
    rw [h81] at h1 h2
    exact Or.inr (Or.inr (inR (Nat.le_trans (Nat.le_add_right _ _) h1) h2))

/-- **The stack argument's alias** on the ghosts. -/
theorem mid_alias {B : Cut2} (hBr : B.rs = gaRs) (hBa : B.aliases = stkA) {g : Nat → BitVec 64} {d : MachineData}
    (h : g 17 + 632#64 = g 19) :
    ∀ q ∈ B.aliases, q.1.eval (B.envAt k g d) = (B.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  have b0 : (B.envAt k g d).base 0 = g 17 := Env.base_eq (regions_at (j := 17) (n := fsz + 8) (by rw [hBr]; rfl))
  have b6 : (B.envAt k g d).base 6 = g 19 := Env.base_eq (regions_at (j := 19) (n := 8) (by rw [hBr]; rfl))
  rw [hBa] at hq
  rw [show q = (.ptr 0 632, 6, 0) from List.mem_singleton.mp hq]
  show (B.envAt k g d).base 0 + BitVec.ofInt 64 632 = (B.envAt k g d).base 6 + BitVec.ofInt 64 0
  rw [b0, b6, show BitVec.ofInt 64 632 = 632#64 from rfl, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  exact h

/-- **A leaf at a cut from 820 on.** -/
theorem Call.midEdge (hp : Pre c) (hit : c.ItOk it) (hin : c.InlShared it) (hs : c.PubShared it)
    (hc : c.CallerOff it) (hcp : c.CallerPool it) {A B : Cut2} (hAr : A.rs = gaRs) (hBr : B.rs = gaRs)
    (hBa : B.aliases = stkA) (hBb : B.bounds = []) {Q Q' : (Nat → BitVec 64) → Prop} {g : Nat → BitVec 64}
    {st s : MachineState} {S : SState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) A (fun g d => c.MidAt it g d ∧ Q g) g st (rtRel c.RtGone))
    (hL : c.LateM it σ ls st.data.dmem) (hR : c.RowsD st.data.dmem) (hm : Match (A.envAt k g st.data) S s.data)
    (hpc : s.pc = Host.addrOf (k + B.i)) {σv : List (Nat × Sym)} (hok : MidOk σv A B S)
    (hσ : ∀ j ∈ midGhosts, σv.lookup j = none) (hQ : Q' (gOf σv (A.envAt k g st.data))) : c.AtM k it B Q' s := by
  have hT := hA.p.1
  have h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := by rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have h8 : g 8 = reg c.m0 .r8 := hA.fixed.regs .r8
  have hw : writesWithin S dirtyM = true := by
    have := hok.1
    simp only [edgeOk2, Bool.and_eq_true] at this
    exact this.1.1.2
  have hT' : c.MidAt it (gOf σv (A.envAt k g st.data)) s.data :=
    hT.congr (hm.df.trans hT.df) fun j hj => gOf_none (hσ j hj) _
  have hk1 : Kept st.data.dmem s.data.dmem := hm.kept_ro hA.wf
  have hs1 : SameOutside st.data.dmem s.data.dmem (c.WS it) := (hm.sameOutside_within hA.wf hw).mono fun a ha =>
    Call.ws_of_lim (k := k) hAr h17 h8 hT.addr ha
  exact ⟨_, σ, ls, hA.next hm hpc hok.1 (fresh2_none (by rw [hBr]; decide)) (mid_alias hBr hBa hT'.stk)
    (fun q hq => by rw [hBb] at hq; cases hq)
    (fun a ha => covered_cov (ex := []) (H' := fun _ => False) (gOf_ok σv (A.envAt k g st.data)) hok.2
      (fun _ h => h) a ha) ⟨hT', hQ⟩, hL.write hp hit hin hs hc hcp hk1 hs1,
    hR.keep fun q hq => hs1 q fun hx => (hp.ws_quiet hit hin hs hc hcp hx).2.2 hq⟩

/-! ## 842 -/

/-- **842 with ZMM0 as it is.** No code is run. -/
theorem Call.at842v {P : (Nat → BitVec 64) → MachineData → Prop} {rel : Option (BitVec 64 → Prop)}
    {g : Nat → BitVec 64} {s : MachineState} (h : At2 k c.m0 fsz c.Out (fun _ _ => False) c842 P g s rel) :
    At2 k c.m0 fsz c.Out (fun _ _ => False) c842v P g s rel := by
  refine ⟨h.pc, h.fixed, ⟨h.wf.noWrap, h.wf.mapped, h.wf.disjointOf⟩, { h.m with vregs := fun r l hl => ?_ }, h.kept,
    h.frame, h.outer, h.born, h.p⟩
  have hl := vlookup_mem hl
  have hl : (r, l) ∈ [(RegMm.mm0, (List.range 8).map (Sym.vreg .mm0))] := hl
  cases List.mem_singleton.mp hl
  intro j hj
  have hj8 : j < 8 := by
    have hj : 64 * j < 512 := hj
    omega
  have e : vlaneAt ((List.range 8).map (Sym.vreg .mm0)) j = Sym.vreg .mm0 j :=
    (by decide +kernel : ∀ j < 8, vlaneAt ((List.range 8).map (Sym.vreg .mm0)) j = Sym.vreg .mm0 j) j hj8
  rw [e]
  rfl

omit [Host] in
theorem inRange_off_add {a : BitVec 64} {o i N : Nat} (hN : N < 2 ^ 64) (h : o + i < N) :
    InRange a N (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact ProverX64V3Clmul.Runtime.inRange_add hN h

omit [Host] in
/-- MdWalks' cuts' regions, spelled out. -/
theorem gaRs_eq : gaRs = [(17, fsz + 8), (Reg64.rdx.idx, 33), (Reg64.rsi.idx, 48), (Reg64.r8.idx, 32),
    (Reg64.rdi.idx, 48), (18, 20), (19, 8), (81, 1)] := rfl

/-- **A cut of MdWalks has its regions within `mdU`.** -/
theorem Call.mdIn {A : Cut2} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s : MachineState}
    {rel : Option (BitVec 64 → Prop)} (hAr : A.rs = gaRs) (hl : A.labels.lookup topologyLabel = some 5)
    (hA : At2 k c.m0 fsz c.Out H A P g s rel) (hstk : g 17 + 632#64 = g 19) (h81 : g 81 = it) :
    A.In (c.mdU it) (c.mdU it) g := by
  have hb5 : (A.envAt k g s.data).base 5 = addrOf topologyLabel := hA.m.labels topologyLabel 5 hl
  have h18 : g 18 = addrOf topologyLabel := by
    rw [← hb5]; exact (Env.base_eq (regions_at (j := 18) (n := 20) (by rw [hAr, gaRs_eq]; rfl))).symm
  have h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := by
    rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have fr : ∀ {o i : Nat}, o + i < fsz + 16 → c.mdU it (g 17 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) :=
    fun h ↦ .inl ⟨_, List.mem_cons_self, by rw [h17]; exact inRange_off_add (by unfold fsz; omega) h⟩
  have rg : ∀ {r : Reg64} {n i : Nat}, (reg c.m0 r, n) ∈ c.regs → n < 2 ^ 64 → i < n →
      c.mdU it (g r.idx + BitVec.ofNat 64 i) := fun hm hn hi ↦
    .inl ⟨_, hm, by rw [hA.fixed.regs]; exact ProverX64V3Clmul.Runtime.inRange_add hn hi⟩
  intro r b n hb i hi
  rw [Cut.regions_get, hAr, gaRs_eq] at hb
  suffices h : c.mdU it (b + BitVec.ofNat 64 i) from ⟨h, fun _ ↦ h⟩
  match r, hb with
  | 0, hb =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    have := fr (o := 0) (i := i) (by unfold fsz at hi ⊢; omega)
    rwa [BitVec.add_zero] at this
  | 1, hb =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    exact rg (r := .rdx) (by simp [Call.regs]) (by norm_num) hi
  | 2, hb =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    exact rg (r := .rsi) (by simp [Call.regs]) (by norm_num) hi
  | 3, hb =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    exact rg (r := .r8) (by simp [Call.regs]) (by norm_num) hi
  | 4, hb =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    exact rg (r := .rdi) (by simp [Call.regs]) (by norm_num) hi
  | 5, hb =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    exact .inl ⟨(addrOf topologyLabel, 20),
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))),
      by rw [h18]; exact ProverX64V3Clmul.Runtime.inRange_add (by norm_num) hi⟩
  | 6, hb =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    rw [← hstk]
    exact fr (o := 632) (i := i) (by unfold fsz; omega)
  | 7, hb =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    exact .inr (by rw [h81]; exact ProverX64V3Clmul.Runtime.inRange_add (by norm_num) hi)
  | _ + 8, hb => simp at hb

/-- **From 820 after a gathered pass to 842.** -/
theorem Call.s820r (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hit : c.ItOk it)
    (hin : c.InlShared it) (hs : c.PubShared it) (hc : c.CallerOff it) (hcp : c.CallerPool it) {s : MachineState}
    (h : c.AtM k it c820r (fun _ => True) s) :
    Eventually (step1 Host.exe) (c.AtM k it c842 fun _ => True) s := by
  obtain ⟨g, σ, ls, hA, hL, hR⟩ := h
  exact At2.walk (cuts := mCuts) (jt := jt) hk hA w820r ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ =>
    .done _ (Call.midEdge hp hit hin hs hc hcp rfl rfl rfl rfl hA hL hR hm hpc w820r_0 (by decide +kernel) trivial),
    trivial⟩

/-- `Call.s841` within its footprint, `mdU` (BETWEEN-STRIP-TABLE). -/
theorem Call.s841A (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hit : c.ItOk it)
    (hin : c.InlShared it) (hs : c.PubShared it) (hc : c.CallerOff it) (hcp : c.CallerPool it) {s : MachineState}
    (h : c.AtM k it c841 (fun _ => True) s) :
    Eventually (step1Acc (c.mdU it) (c.mdU it) Host.exe) (c.AtM k it c842 fun _ => True) s := by
  obtain ⟨g, σ, ls, hA, hL, hR⟩ := h
  exact At2.walkIn (cuts := mCuts) (jt := jt) hk hA
      (Call.mdIn rfl rfl hA hA.p.1.stk hA.p.1.addr) w841 ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm, _, hpc⟩ =>
    .done _ (Call.midEdge hp hit hin hs hc hcp rfl rfl rfl rfl hA hL hR hm hpc w841_0 (by decide +kernel) trivial),
    trivial⟩

/-! ## What the code reads -/

/-- **From the return of `replicate` to 842.** -/
theorem Call.s841 (hp : Pre c) (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hit : c.ItOk it)
    (hin : c.InlShared it) (hs : c.PubShared it) (hc : c.CallerOff it) (hcp : c.CallerPool it) {s : MachineState}
    (h : c.AtM k it c841 (fun _ => True) s) :
    Eventually (step1 Host.exe) (c.AtM k it c842 fun _ => True) s :=
  (Call.s841A hp hk hit hin hs hc hcp h).step1

/-! ## What the code reads -/

section
variable {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s : MachineState}
  {rel : Option (BitVec 64 → Prop)}

/-- **A word of the window's header** (region `1`) is the entry's. -/
theorem mid_header (hp : Pre c) (hit : c.ItOk it) (hin : c.InlShared it) (hs : c.PubShared it)
    (hc : c.CallerOff it) (hAr : A.rs = gaRs) (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) A P g s rel)
    (hL : c.LateM it σ ls s.data.dmem) {o v : Nat} (ho : o + 8 ≤ 33)
    (hu : UsizeAt c.m0.dmem (off c.a.win o) v) : (A.envAt k g s.data).load 1 o 8 = BitVec.ofNat 64 v := by
  obtain ⟨_, _, -, -, -, hrdx, -⟩ := hp.argRegions
  have b1 : (A.envAt k g s.data).base 1 = c.a.win := by
    have h1 : (A.envAt k g s.data).base 1 = g Reg64.rdx.idx :=
      Env.base_eq (regions_at (j := Reg64.rdx.idx) (n := 33) (by rw [hAr]; rfl))
    rw [h1, hA.fixed.regs .rdx]
    exact hrdx
  refine ProverAsm.Commit.X64.Twiddle.UsizeAt.load ?_
  rw [b1]
  refine hL.core.usize hu fun i hi => ?_
  have hq : InRange c.a.win 33 (off c.a.win o + BitVec.ofNat 64 i) := by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ProverX64V3Clmul.Runtime.inRange_add (by omega) (by omega)
  exact hp.header_off hit hin hs hc (Nat.lt_of_lt_of_le hq (by decide)) (by rw [hrdx]; exact hq)

/-- **`TOPOLOGY`'s counts** (region `5`). -/
theorem mid_topo (hp : Pre c) (hsh : c.OffShared it) (hin : c.InlShared it)
    (hl : A.labels.lookup topologyLabel = some 5) (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) A P g s rel)
    (hL : c.LateM it σ ls s.data.dmem) : ∃ perf eff, (A.envAt k g s.data).load 5 0 8 = BitVec.ofNat 64 perf ∧
      (A.envAt k g s.data).load 5 8 8 = BitVec.ofNat 64 eff ∧ c.T = perf + eff ∧ 1 ≤ c.T := by
  obtain ⟨perf, eff, hw0, hw8, -, hT, h1⟩ := (hL.ready hp hsh hin).1.1
  have hb5 : (A.envAt k g s.data).base 5 = addrOf topologyLabel := hA.m.labels topologyLabel 5 hl
  refine ⟨perf, eff, ProverAsm.Commit.X64.LeafHash.load_of_wordAt (by decide) ?_,
    ProverAsm.Commit.X64.LeafHash.load_of_wordAt (by decide) ?_, hT, h1⟩
  · rw [hb5, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact hw0
  · rw [hb5]
    exact hw8

/-- **The stack argument** is none of the bytes that may differ from the entry. -/
theorem Pre.arg_off (hp : Pre c) (hit : c.ItOk it)
    (harg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q) (hc : c.CallerOff it)
    (hcp : c.CallerPool it) (hm : Mapped c.m0.dmem (off (rspOf c.m0) 8) 8) {q : BitVec 64}
    (hq : InRange (off (rspOf c.m0) 8) 8 q) : ¬ c.LateS it q := by
  have h632 : InRange (c.fbase + BitVec.ofNat 64 632) 8 q := by
    have h8 : off (rspOf c.m0) 8 = c.fbase + BitVec.ofNat 64 632 := by
      show rspOf c.m0 + BitVec.ofNat 64 8 = rspOf c.m0 - BitVec.ofNat 64 624 + BitVec.ofNat 64 632
      bv_omega
    rwa [h8] at hq
  have hreg : InRegions c.regs q := ⟨_, List.mem_cons_self,
    (BarFix.sub h632 (by decide) (by decide) : InRange c.fbase 640 q)⟩
  obtain ⟨hall, -⟩ := hp.entry_facts
  have hsrc : NoWrap (reg c.m0 .r8) 32 := (hall (reg c.m0 .r8, 32) (by simp)).1
  have hnw : NoWrap (off (rspOf c.m0) 8) 8 := by
    have hal := hp.align
    have hr := (rspOf c.m0).isLt
    unfold NoWrap off
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  exact hp.far_lateS (harg q hq).2 (not_gone (harg q hq).1 (BarFix.mapped hm hq) (hc.argScr q hq)) (hc.argScr q hq)
    (hc.argWindow q hq) (fun hx => ProverX64V3Clmul.Runtime.not_inRange_of_apart hp.argSrc hnw hsrc hx hq)
    (fun e => hit.1 (e ▸ hreg)) fun hT => hp.late_bytes hT (hcp.arg q hq)

/-- **The stack argument, the sink's vtable** (region `6`), is the entry's. -/
theorem mid_arg (hp : Pre c) (hit : c.ItOk it)
    (harg : ∀ q, InRange (off (rspOf c.m0) 8) 8 q → ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q) (hc : c.CallerOff it)
    (hcp : c.CallerPool it) (hAr : A.rs = gaRs) (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) A P g s rel)
    (h19 : g 17 + 632#64 = g 19) (hL : c.LateM it σ ls s.data.dmem) :
    (A.envAt k g s.data).load 6 0 8 = c.a.sink.vtable := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hmap, hsa,
    -⟩ := hp.pre
  have h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 624 := by
    have := hA.fixed.base
    show g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz
    rw [← this, BitVec.add_sub_cancel]
  have b6 : (A.envAt k g s.data).base 6 = off (rspOf c.m0) 8 := by
    have h1 : (A.envAt k g s.data).base 6 = g 19 :=
      Env.base_eq (regions_at (j := 19) (n := 8) (by rw [hAr]; rfl))
    rw [h1, ← h19, h17]
    show rspOf c.m0 - BitVec.ofNat 64 624 + 632#64 = rspOf c.m0 + BitVec.ofNat 64 8
    bv_omega
  have hw : WordAt c.m0.dmem (off (rspOf c.m0) 8) 8 c.a.sink.vtable.toNat := ⟨hmap, hsa⟩
  have h : (A.envAt k g s.data).load 6 0 8 = BitVec.ofNat 64 c.a.sink.vtable.toNat := by
    refine ProverAsm.Commit.X64.LeafHash.load_of_wordAt (by decide) ?_
    rw [b6, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact hw.of_agree fun i hi => hL.core.mem _ (hp.arg_off hit harg hc hcp hmap (ProverAsm.Runtime.inRange_ofLt hi))
  rw [h, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end

end

end

#guard_axioms Call.midEdge
#guard_axioms Call.at842v
#guard_axioms mid_header
#guard_axioms mid_arg

end ProverX64V3Clmul.Ntt.Transform
