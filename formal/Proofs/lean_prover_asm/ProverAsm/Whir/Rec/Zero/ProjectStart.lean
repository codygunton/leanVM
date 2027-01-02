module

public import ProverAsm.Whir.Rec.Zero.EntryProject
public import ProverAsm.Whir.Rec.Zero.ProjectWalks
public import ProverAsm.Whir.Rec.Commit.Sum58Walk
import all ProverAsm.Whir.Rec.Zero.ProjectWalks
import ProverAsm.Whir.Rec.Commit.SlotsNew
import ProverAsm.Whir.Open.Calls.Quiet
import ProverAsm.Heavy

/-!
# The projection's job up to its dispatch (x86-64)

`project_start`: from directive 250 the code takes the thread's block from `__tls_get_addr`, sets `IN_TASK`, and comes to the dispatch (272) or, for one task or one thread, to its own loop (382).
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64 ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights
open ProverAsm.Whir.Open (FrLow itAt Lead one_eq tls_step)
open ProverAsm.Commit.X64.Keep (add_nat ult_nat eq_nat)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover

set_option linter.unusedSectionVars false

@[expose] public section

/-- The ranges that the code writes before the dispatch. -/
def limU : List (Nat × Nat × Nat) := [(0, 16, 24), (0, 48, 56), (0, 168, 176), (0, 232, 240), (0, 688, 696), (0, 936, 944), (2, 0, 1)]

/-- The words that they leave, with the values of the registers. -/
def wantU : List (Nat × Reg64) := [(40, .r15), (160, .r12), (224, .rbx), (680, .rbp), (928, .r14)]

/-- What the leaves of `wU` are. -/
def uOk (S : SState) : Bool :=
  writesWithin S limU && S.reg .rsp == some (.ptr 0 8) && S.reg .r13 == some (.var 18) && hasWord atU S 0 16 (.bin .add .W64 (.var 20) (.label inTaskDtpoffLabel)) && wantU.all fun x ↦ hasWord atU S 0 (x.1 + 8) (.reg x.2)

/-- The ghosts of the code. -/
def gU [Kraken.Labels] (m0 : MachineData) (tb : BitVec 64) (perf eff t : Nat) : Nat → BitVec 64
  | 17 => rspOf m0 - BitVec.ofNat 64 (recFrame + 8)
  | 30 => addrOf topologyLabel
  | 31 => itAt tb
  | 23 => BitVec.ofNat 64 perf
  | 24 => BitVec.ofNat 64 eff
  | 20 => tb
  | 18 => BitVec.ofNat 64 t
  | _ => 0

end

public section

theorem u_ok : uOk wU.S0 = true ∧ uOk wU.S1 = true := by decide +kernel

theorem task_mem [Kraken.Labels] : (addrOf inTaskTlsIndexLabel, 16) ∈ readOnly :=
  List.mem_append_left _ (List.mem_append_right _ (by simp [recRo, tlsIndexRegions]))

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {k t : Nat} {s0 st : MachineState} {R : MachineState → Prop}

/-- **To the dispatch of the projection, or to the code's own loop over the tasks.** `s1` is the state at the return of `__tls_get_addr`. -/
theorem project_start (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hp : Placed recCode k) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr")
    (hSr : Sr + (recFrame + 8) ≤ S) (hto : ¬ InRange (addrOf topologyLabel) topoBytes (itAt tb)) (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' own st.data)
    (r13 : reg st.data .r13 = BitVec.ofNat 64 t) (ht : t < 2 ^ 62) (hpc : st.pc = Host.addrOf (k + 250)) (hr : Reaches s0 st)
    (cont : ∀ s1 st' σ2, Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem own recFrame σ2 lines' own [(0, 0)] s1 → Lead m0 recFrame tb s1 st'.data → FrSame m0 recFrame frN (frOf limU) s1.dmem st'.data.dmem →
      reg st'.data .r13 = BitVec.ofNat 64 t → FrWord m0 8 (itAt tb).toNat st'.data → (∀ x ∈ wantU, FrWord m0 x.1 (reg st.data x.2).toNat st'.data) →
      (st'.pc = Host.addrOf (k + 272) ∧ 2 ≤ T ∧ 2 ≤ t ∨ st'.pc = Host.addrOf (k + 382)) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hfr : recFrame = 7816 := rfl
  have hS : recFrame + 8 ≤ S := by omega
  have H := home_of hE hI htb
  have hAr := args_of hE hI
  have hT : T < 2 ^ 56 := hE.few.2.2
  let g := gv st.data [] (rspOf m0 - BitVec.ofNat 64 (recFrame + 8)) []
  have hA : WideAt m0 recFrame [] atT g := rfl
  have hE0 : Extra S m0 st.data [] := ⟨fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil, List.Pairwise.nil⟩
  refine seg_walk H hS hp hk wT hA hE0 hpc (fun p hp' ↦ .inl (List.mem_singleton.mp hp')) (fun w' hw' ↦ absurd hw' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil)
    (fun p hp' ↦ absurd hp' List.not_mem_nil) (fun p hp' ↦ absurd hp' List.not_mem_nil) ⟨rfl, trivial⟩ hr ⟨fun s1 hl hr1 ↦ ?_, trivial⟩
  obtain ⟨M1, -, rg1, -⟩ := seg_leaf H hAr hS hk hA hE0 (fun _ h ↦ h) hl (f' := recFrame + 8) (o := 0) rfl (by omega) (lim := [(0, 0, 8)]) (by decide +kernel) fun p hp' ↦ .inl (by rw [List.mem_singleton.mp hp']; decide)
  have hc := hE.pre.2.2.2.2.1.2.2.2.2.2.2.2
  refine (eventually_reaches (tls_step H hAr htls hplt hSr (by decide) (by decide) M1.kept hl.2.2.1 (ro_of hE hI) task_mem ⟨hc.1, ((ro_of hE hI).off _ task_mem).1.1, hc.2.1⟩ (rg1 .rdi (v := .label inTaskTlsIndexLabel) rfl)
    (Q := fun s2 ↦ ∃ σ2, s2.pc = Host.addrOf (k + 252) ∧ reg s2.data .rax = tb ∧ Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 st.data.dmem own recFrame σ2 lines' own [(0, 0)] s2.data ∧
      ∀ r, calleeSaved r = true → reg s2.data r = reg st.data r) fun s2 σ2 p2 ax k2 cs f2 o2 q2 ↦ .done _ ⟨σ2, p2.trans hl.2.2.2, ax, ?_, fun r hr ↦ (cs r hr).trans ?_⟩)).bind fun s2 ⟨⟨σ2, p2, ax, M2, cs⟩, hr2⟩ ↦ ?_
  · have := M1.frame.trans f2
    rw [List.append_nil] at this
    exact ⟨⟨k2, this, M1.same.trans o2, M1.sub⟩, fun q hq ↦ (q2 q hq).trans (M1.state q hq)⟩
  · cases r <;> first | exact absurd hr (by decide) | exact rg1 .rbx (v := .reg .rbx) rfl | exact rg1 .rbp (v := .reg .rbp) rfl | exact rg1 .r12 (v := .reg .r12) rfl | exact rg1 .r13 (v := .reg .r13) rfl | exact rg1 .r14 (v := .reg .r14) rfl | exact rg1 .r15 (v := .reg .r15) rfl
  have hk2 := M2.kept
  obtain ⟨⟨perf, eff, t1, t2, t3, t4, t5⟩, hro1, -⟩ := topo_readOk H hAr hk2
  have hro2 := task_readOk H hAr hS hAr.task hk2
  have hap : Apart (addrOf topologyLabel) 20 (itAt tb) 1 := Fragment.apart_of_disjoint (by decide) (by decide) hro1.wrap hro2.wrap fun q h1 h2 ↦ hto (one_eq h2 ▸ h1)
  have hA2 : Reads atU recFrame 8 S m0 s2.data.dmem (gU m0 tb perf eff t) [(addrOf topologyLabel, 20), (itAt tb, 1)] := by
    refine ⟨rfl, fun r hr ↦ ?_, List.pairwise_pair.mpr hap, by decide⟩
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hro1
    · obtain rfl := List.mem_singleton.mp hr
      exact hro2
  have e1 : BinOp.apply .add .W64 (BitVec.ofNat 64 eff) (BitVec.ofNat 64 perf) = BitVec.ofNat 64 T := by rw [add_nat, t4, Nat.add_comm]
  have eit : (Sym.bin .add .W64 (.var 20) (.label inTaskDtpoffLabel)).eval (atU.envAt k (gU m0 tb perf eff t) s2.data) = itAt tb := by
    show BinOp.apply .add .W64 tb (addrOf inTaskDtpoffLabel) = _
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
  refine ro_walk H hAr hA2 hk2 hS hp wU p2 ?_ ?_ ?_ ?_ ?_ rfl rfl ⟨trivial, trivial, trivial, trivial⟩ (hr1.trans hr2) ?_
  · intro q hq
    simp only [atU, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · rw [show (Sym.ptr 0 8) = Sym.ptr 0 ((0 + 8 : Nat) : Int) from rfl, hA2.eval_ptr (k := k) 0]
      exact hk2.rsp.trans (by unfold slot; simp)
    · exact ax
    · exact (cs .r13 rfl).trans r13
  · intro w hw hw0
    simp only [atU, topoW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> exact absurd hw0 (by decide)
  · intro w hw hw0
    simp only [atU, topoW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · intro i hi
      have hi : i < 1 := hi
      obtain rfl : i = 0 := by omega
      exact (hk2.inTask.byte (i := 0) (by decide)).trans rfl
    · intro i hi
      have := known_word (d := s2.data) (word_nat t1) hi
      show s2.data.dmem.get? (addrOf topologyLabel + BitVec.ofNat 64 (0 + i)) = _
      rw [Nat.zero_add]
      exact this
    · intro i hi
      have := known_word (d := s2.data) (word_nat t2) hi
      show s2.data.dmem.get? (addrOf topologyLabel + BitVec.ofNat 64 (8 + i)) = _
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      exact this
    · intro i hi
      have hi : i < 4 := hi
      have := t3.byte hi
      show s2.data.dmem.get? (addrOf topologyLabel + BitVec.ofNat 64 (16 + i)) = _
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      refine this.trans ?_
      have h4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases h4 with rfl | rfl | rfl | rfl <;> rfl
  · intro q hq
    obtain rfl := List.mem_singleton.mp hq
    rfl
  · intro p hp'
    obtain rfl := List.mem_singleton.mp hp'
    show (Sym.bin .add .W64 (.var 20) (.label inTaskDtpoffLabel)).eval (atU.envAt k (gU m0 tb perf eff t) s2.data) = itAt tb + BitVec.ofInt 64 0
    rw [eit]
    exact (BitVec.add_zero _).symm
  have hwf := hA2.wf (k := k) H hAr hk2 hS
  have key : ∀ {lf : Leaf} {st' : MachineState}, lf.Holds (atU.envAt k (gU m0 tb perf eff t) s2.data) k st' → uOk lf.S = true → (st'.pc = Host.addrOf (k + 272) ∧ 2 ≤ T ∧ 2 ≤ t ∨ st'.pc = Host.addrOf (k + 382)) → Reaches s0 st' →
      Eventually (step1 Host.exe) R st' := by
    intro lf st' hl hok hpc' hr'
    simp only [uOk, Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨hw, u1⟩, u2⟩, u3⟩, u4⟩ := hok
    obtain ⟨l1, l2, l3⟩ := lead_leaf H hAr hS hA2 hwf hl (F' := recFrame) (b := 8) rfl hw (fun p hp ↦ by
      simp only [limU, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      iterate 6 exact .inl (by decide)
      exact .inr ⟨1, rfl, rfl, Nat.le_refl _⟩)
    have rs : rspOf st'.data = rspOf s2.data := by
      refine ((hl.1.regs .rsp _ u1).trans ((hA2.eval_ptr (k := k) 0).trans ?_)).trans hk2.rsp.symm
      unfold slot; simp
    refine cont s2.data st' σ2 M2 ⟨rs, (hl.1.df.trans rfl).trans hk2.df, l3, l1⟩ l2 (hl.1.regs .r13 _ u2) ?_ (fun x hx ↦ ?_) hpc' hr'
    · have := ro_fr hA2 hl (o := 8) u3
      rwa [eit] at this
    · have h5 := ro_fr hA2 hl (List.all_eq_true.mp u4 x hx)
      rwa [show (Sym.reg x.2).eval (atU.envAt k (gU m0 tb perf eff t) s2.data) = reg s2.data x.2 from rfl, cs x.2 ((show ∀ x ∈ wantU, calleeSaved x.2 = true by decide) x hx)] at h5
  refine ⟨fun st' hl hr' ↦ key hl u_ok.1 (.inr hl.2.2) hr', fun st' hl hr' ↦ key hl u_ok.2 (.inr hl.2.2) hr', fun st' hl hr' ↦ key hl u_ok.2 (.inl ⟨hl.2.2, ?_⟩) hr', trivial⟩
  have h2 : (CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 eff) (BitVec.ofNat 64 perf)) (BitVec.ofNat 64 1) || CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 eff) (BitVec.ofNat 64 perf)) (BitVec.ofNat 64 1)) = false := hl.2.1.1
  have h3 : CmpOp.apply .ult .W64 (BitVec.ofNat 64 t) (BitVec.ofNat 64 2) = false := hl.2.1.2.1
  rw [e1, ult_nat (by omega) (by decide), eq_nat (by omega) (by decide), Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not] at h2
  rw [ult_nat (by omega) (by decide), decide_eq_false_iff_not] at h3
  omega

end

#guard_axioms project_start

end

end ProverAsm.Whir.Rec.Zero
