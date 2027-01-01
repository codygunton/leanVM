module

public import ProverAsm.Layout.X64.Build.FencesTail
public import ProverAsm.Layout.X64.Build.D2.Steps
public import ProverAsm.Commit.X64.Absorb.Div
public import ProverAsm.Commit.X64.LeafHash.Basic

/-!
# The pad tail's dispatch (D2): the inline path and the start, run (x86-64)

- `loop_run`: the inline loop from task `t`, to D2's end with the rest zeroed.
- `start_step`: from S2's end, to the publication, or by the loop, or at once, to D2's end.
-/

namespace ProverAsm.Layout.X64.Build.D2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Layout.X64.Build.T
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

set_option Elab.async false

public section

section
variable [Host] {rt₀ rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {cold : Option Nat} {pool wp cell : BitVec 64}
    {sc
    : Scratches}
    {a : BuildArgs} {k : Nat}
  {tb : BitVec 64} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

/-- **D2's end**: the facts after it. -/
abbrev EndAt (cold : Option Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches)
    (a : BuildArgs) (k : Nat) (tb : BitVec 64)
    (m0 : MachineData) (st : MachineState) : Prop :=
  ∃ g, AtT k m0 c1552 (PSk cold rt S σ0 T pool wp cell sc a k tb (tb + addrOf inTaskDtpoffLabel) m0) g st

/-- The loop's body, from its head to its `memset`. -/
theorem body_step (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S)
    (hms : MemsetSpec rt Sr) {t : Nat}
    (hA : AtT k m0 cMS (LoopAt cold rt S σ0 T pool wp cell sc a k tb m0 t (65536 * t)) g st) :
    Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', AtT k m0 cMR (LoopAt cold rt S σ0 T pool wp cell sc a k tb m0 t
        (min (65536 * (t + 1)) (g 183).toNat)) g' st2 ∧
      g' 183 = g 183) st := by
  obtain ⟨H, h260, htn, hJ⟩ := hA.p
  have hn := rest_le H
  obtain ⟨n, hnd⟩ : ∃ n, n = (g 183).toNat := ⟨_, rfl⟩
  have hlt : 65536 * t < (g 183).toNat := by unfold nT at htn; omega
  -- the `div`'s quotient and remainder as ghosts 261 and 262
  have keep : ∀ {g' : Nat → BitVec 64}, (∀ j < 261, g' j = g j) → LoopAt cold rt S σ0 T pool wp cell sc a k tb m0 t
      (65536 * t) g' st.data := fun he ↦
    ⟨H.congr fun j hj ↦ he j (by omega), (he 260 (by omega)).trans h260, by rw [he 183 (by omega)]; exact htn, by
        rw [he 183 (by omega)]; exact hJ⟩
  have hA1 := At2.update (At2.update hA (j := 261) (x := BitVec.ofNat 64 (n / 65536)) (by decide) (by decide) (by
      decide +kernel) (fun _ ↦ Iff.rfl)
    (keep fun j hj ↦ setG_ne (by omega))) (j := 262) (x := BitVec.ofNat 64 (n % 65536)) (by decide) (by decide) (by
    decide +kernel) (fun _ ↦ Iff.rfl)
    (keep fun j hj ↦ by rw [setG_ne (by omega), setG_ne (by omega)])
  generalize hg1 : setG (setG g 261 (BitVec.ofNat 64 (n / 65536))) 262 (BitVec.ofNat 64 (n % 65536)) = g1 at hA1
  have e183 : g1 183 = g 183 := by rw [← hg1, setG_ne (by decide), setG_ne (by decide)]
  have e261 : g1 261 = BitVec.ofNat 64 (n / 65536) := by rw [← hg1, setG_ne (by decide), setG_eq]
  have e262 : g1 262 = BitVec.ofNat 64 (n % 65536) := by rw [← hg1, setG_eq]
  have v183 : g1 183 = BitVec.ofNat 64 n := by rw [e183, hnd]; exact self_ofNat _
  have h260' := hA1.p.2.1
  rw [← e183]
  -- after the `div`
  have fin : ∀ {S : SState} {i : Nat} {st1 : MachineState}, walkT cMS cutsD2 limF false tgtD chkM i (afterD S) = true →
      st1.pc = Host.addrOf (k + i) →
      Match (cMS.envAt k g1 st.data) (afterD S) st1.data → i ∉ fenceD2.B → Eventually (step1 Host.exe) (fun st2 ↦ ∃ g', AtT k m0 cMR
          (LoopAt cold rt _ σ0 T pool wp cell sc a k tb m0 t
        (min (65536 * (t + 1)) (g1 183).toNat)) g' st2 ∧ g' 183 = g1 183) st1 := fun hw hpc hm hi ↦ by
    refine AtT.walkB hp hA1 hw hpc hm (fun lf hc hlf st' hl ↦ ?_) hi
    unfold chkM at hc
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.isEmpty_iff] at hc
    obtain ⟨ho, (⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩ | hx) | hx⟩ := hc
    · rcases hlf with ⟨i, h', -⟩ | ⟨t', h', -⟩ | ⟨t', l, h', h2, h3, h4, h5⟩
      · rw [c1] at h'; cases h'
      · rw [c1] at h'; cases h'
      · have hi : t'.e.B.i = 1226 := h2
        rw [hi] at h3
        obtain rfl := Option.some.inj h3
        exact memset_step h hSr hms hA1 ho c1 c2 c3 c4 c5 c6 h5 hl
    · have := mem_of_allOf hl.2.1 (List.contains_iff_mem.1 hx)
      rw [show (SBool.not (.cmp .ult .W64 (.var 260) ceilU)).eval (cMS.envAt k g1 st.data) = false from
        lt_eval (by omega) h260' (by rw [hnd]; exact htn) e261 e262] at this
      cases this
    · have := mem_of_allOf hl.2.1 (List.contains_iff_mem.1 hx)
      rw [show (SBool.cmp .eq .W64 (.var 183) (.bin .mul .W64 (.lit 65536) (.var 260))).eval (cMS.envAt k g1 st.data) =
          false from
        eqn_eval v183 h260' (by omega) (by omega)] at this
      cases this
  have hok := body_ok
  unfold bodyOk at hok
  split at hok
  swap
  · cases hok
  rename_i lv hr
  have hall := List.all_eq_true.1 hok
  refine hp.walkFrom (by decide +kernel) hr hA1.wf (fun lf hl ↦ ?_) hA1.pc hA1.m fun lf hl st1 h1 ↦ ?_
  · have := hall lf hl
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    rcases this.2 with hx | hx
    · rw [hx.1.1.1]; trivial
    · rw [hx.1.1]; trivial
  · have := hall lf hl
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    obtain ⟨⟨⟨hdx, hcx⟩, -⟩, hx⟩ := this
    obtain ⟨hm, hcs, hpc⟩ := h1
    obtain ⟨d1, pc1⟩ := st1
    rcases hx with ⟨⟨⟨hs, hcn⟩, hax⟩, hw⟩ | ⟨⟨hs, hax⟩, hw⟩
    · rw [hs] at hpc
      change pc1 = Host.addrOf (k + 1207) at hpc
      subst hpc
      have hsm : n < 2 ^ 32 := small_eval v183 (by omega) (mem_of_allOf hcs (List.contains_iff_mem.1 hcn))
      have hq := ProverAsm.Commit.X64.Absorb.div32_apply n 65536 hsm (by decide)
      refine Eventually.bind (step_div (Or.inl rfl) (r := .rcx) (i := 261) (j := 262) (hp.infix (by decide) div1207) hm (by
          rw [hm.regs .rdx _ hdx]; rfl)
        (by rw [hm.regs .rcx _ hcx]; exact (by decide : low .W32 (BitVec.ofNat 64 65536) ≠ 0))
        (by
          rw [hm.regs .rax _ hax, hm.regs .rcx _ hcx]
          show g1 261 = udivW .W32 (UnOp.apply .trunc .W32 (g1 183)) (BitVec.ofNat 64 65536)
          rw [e261, v183, hq.1])
        (by
          rw [hm.regs .rax _ hax, hm.regs .rcx _ hcx]
          show g1 262 = umodW .W32 (UnOp.apply .trunc .W32 (g1 183)) (BitVec.ofNat 64 65536)
          rw [e262, v183, hq.2])) fun s' ⟨hps, hms'⟩ ↦ fin hw hps hms' (by decide +kernel)
    · rw [hs] at hpc
      change pc1 = Host.addrOf (k + 1198) at hpc
      subst hpc
      have hq := ProverAsm.Commit.X64.Absorb.div64_apply n 65536 (by omega) (by decide)
      refine Eventually.bind (step_div (Or.inr rfl) (r := .rcx) (i := 261) (j := 262) (hp.infix (by decide) div1198) hm (by
          rw [hm.regs .rdx _ hdx]; rfl)
        (by rw [hm.regs .rcx _ hcx]; exact (by decide : low .W64 (BitVec.ofNat 64 65536) ≠ 0))
        (by
          rw [hm.regs .rax _ hax, hm.regs .rcx _ hcx]
          show g1 261 = udivW .W64 (g1 183) (BitVec.ofNat 64 65536)
          rw [e261, v183, hq.1])
        (by
          rw [hm.regs .rax _ hax, hm.regs .rcx _ hcx]
          show g1 262 = umodW .W64 (g1 183) (BitVec.ofNat 64 65536)
          rw [e262, v183, hq.2])) fun s' ⟨hps, hms'⟩ ↦ fin hw hps hms' (by decide +kernel)

/-- After a chunk: the next task, or D2's end. -/
theorem next_step (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    {t : Nat}
    (hA : AtT k m0 cMR (LoopAt cold rt S σ0 T pool wp cell sc a k tb m0 t (min (65536 * (t + 1)) (g 183).toNat)) g st) :
    Eventually (step1 Host.exe) (fun st2 ↦ (∃ g', AtT k m0 cMS (LoopAt cold rt S σ0 T pool wp cell sc a k tb m0 (t + 1)
        (65536 * (t + 1))) g' st2 ∧
      g' 183 = g 183) ∨ EndAt cold rt S σ0 T pool wp cell sc a k tb m0 st2) st := by
  obtain ⟨H, h260, htn, hJ⟩ := hA.p
  have hn := rest_le H
  refine AtT.walkB hp hA next_ok hA.pc hA.m fun lf hc hlf st' hl ↦ ?_
  unfold chkR at hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
  obtain ⟨ho, hc⟩ := hc
  have hls := last_eval (E := cMR.envAt k g st.data) (n := (g 183).toNat) (t := t) (self_ofNat _) hn h260 htn
  rcases hlf with ⟨i, h', hs, hp', -⟩ | ⟨t', h', h2, h3⟩ | ⟨t', l, h', -⟩
  · cases hp'
  · rcases hc with ⟨hs, hcn⟩ | ⟨⟨hs, hcn⟩, hg⟩
    · have hi : t'.e.B.i = 1552 := by rw [h'] at hs; exact Stop.at.inj hs
      rw [hi] at h2
      obtain rfl := Option.some.inj h2
      have := edge_step h hS8 hA rfl H hJ ho h' rfl ⟨rfl, rfl, rfl, rfl⟩ h3 hl
      have hv := mem_of_allOf hl.2.1 (List.contains_iff_mem.1 hcn)
      rw [hls, decide_eq_true_eq] at hv
      refine .done _ (.inr ⟨_, this.imp (this.p.1.done h ?_)⟩)
      rw [this.p.2.1 183 (by omega)]
      unfold nT at hv
      omega
    · have hi : t'.e.B.i = 1186 := by rw [h'] at hs; exact Stop.at.inj hs
      rw [hi] at h2
      obtain rfl := Option.some.inj h2
      have := edge_step h hS8 hA rfl H hJ ho h' rfl ⟨rfl, rfl, rfl, rfl⟩ h3 hl
      have hv := mem_of_allOf hl.2.1 (List.contains_iff_mem.1 hcn)
      rw [hls, decide_eq_false_iff_not] at hv
      have e183 := this.p.2.1 183 (by omega)
      have hlt : t + 1 < nT (g 183).toNat := by omega
      have hm : min (65536 * (t + 1)) (g 183).toNat = 65536 * (t + 1) := by unfold nT at hlt; omega
      refine .done _ (.inl ⟨_, this.imp ⟨by rw [← hm]; exact this.p.1, ?_, by rw [e183]; exact hlt, by
          rw [e183]; unfold nT at hlt; omega⟩, e183⟩)
      exact (gOf_some hg).trans (next_eval h260)
  · rcases hc with ⟨hs, -⟩ | ⟨⟨hs, -⟩, -⟩ <;> rw [hs] at h' <;> rcases h' with h' | h' <;> cases h'

/-- **The inline loop**, by the tasks left. -/
theorem loop_run (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S)
    (hms : MemsetSpec rt Sr) :
    ∀ m t g st, nT (g 183).toNat - t < m → AtT k m0 cMS (LoopAt cold rt S σ0 T pool wp cell sc a k tb m0 t
        (65536 * t)) g st
        →
      Eventually (step1 Host.exe) (EndAt cold rt S σ0 T pool wp cell sc a k tb m0) st := by
  intro m
  induction m with
  | zero => intro t g st hm; omega
  | succ m ih =>
    intro t g st hm hA
    refine Eventually.bind (body_step hp h hSr hms hA) fun st1 ⟨g1, h1, e1⟩ ↦ ?_
    rw [← e1] at h1
    refine Eventually.bind (next_step hp h (by omega) h1) fun st2 h2 ↦ ?_
    rcases h2 with ⟨g2, h2, e2⟩ | h2
    · refine ih (t + 1) g2 st2 ?_ h2
      have := hA.p.2.2.1
      rw [e2, e1]
      omega
    · exact .done _ h2

/-- **The caller's word** at `472(%rsp)` is as at the start at a cut whose frame says so. -/
theorem pub_word (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : AtB k σ0 T sc a (tb + addrOf inTaskDtpoffLabel) m0 A P g st) (h0 : A.rs[0]? = some (17, 2888 + 8))
    (hb : 0 ∉ A.born) (hro : 0 ∉ A.ro)
    (hd : (A.dirty.all fun x ↦ if x.1 = 0 then decide (x.2.2 ≤ 480) || decide (488 ≤ x.2.1) else match A.rs[x.1]? with
      | some q => decide (x.2.2 ≤ q.2) | none => true) = true) (h91 : g 91 = pubW m0) :
    ∀ w ∈ wPub, ∀ i < w.n, st.data.dmem.get? ((A.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (Sym.byteOf (w.v.eval (A.envAt k g st.data)) i) := fun w hw i hi ↦ by
  obtain rfl := List.mem_singleton.1 hw
  have hi : i < 8 := hi
  have hr0 := Fragment.region0 hA h0 st.data
  have hb0 : (A.envAt k g st.data).base 0 = Fragment.fragBase m0 := ProverAsm.Commit.X64.Keep.base0 hA h0 st.data
  have hfb := Fragment.fragBase_toNat (m := m0) h.frame.1
  have hfn : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  have hq : (Fragment.fragBase m0 + BitVec.ofNat 64 (480 + i)).toNat = (rspOf m0).toNat - 8 + (480 + i) := by
    rw [toNat_add_ofNat _ _ (by omega), hfb]
  have hm := (frame_firm h hS8 (.inl (inR (Fragment.fragBase m0) (show 480 + i < 2896 by omega)))).1
  show st.data.dmem.get? ((A.envAt k g st.data).base 0 + BitVec.ofNat 64 (480 + i)) = some (Sym.byteOf (g 91) i)
  rw [hb0, hA.frame _ fun hx ↦ ?_]
  · have hw : WordAt m0.dmem (rspOf m0 + 472#64) 8 (pubW m0).toNat := by
      refine ⟨fun j hj ↦ ?_, ?_⟩
      · have := (frame_firm h hS8 (.inl (inR (Fragment.fragBase m0) (show 480 + j < 2896 by omega)))).1
        rwa [Fragment.fragBase_add m0 (by omega), show 480 + j - 8 = 472 + j by omega, ← add_ofNat_add] at this
      · rw [pubW, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (ProverAsm.Commit.X64.LeafHash.wordOf_lt _ _ (Nat.le_refl 8))]
    have := hw.byte hi
    rw [Fragment.fragBase_add m0 (by omega), show 480 + i - 8 = 472 + i by omega, ← add_ofNat_add, h91]
    rw [ProverAsm.Commit.X64.Keep.byteOf_digit]
    exact this
  · rcases hx with ⟨x, hx, b, n, hr, h1, h2⟩ | hx | hx | hx
    · have hdx := List.all_eq_true.1 hd x hx
      by_cases hz : x.1 = 0
      · rw [hz] at hr
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hr0.symm.trans hr))
        simp only [hz, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hdx
        omega
      · simp only [hz, ↓reduceIte] at hdx
        have hr' : (A.regions g)[x.1]? = some (b, n) := hr
        rw [Cut.regions_get] at hr'
        cases hq' : A.rs[x.1]? with
        | none => rw [hq'] at hr'; cases hr'
        | some q =>
          rw [hq'] at hr' hdx
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hr')
          have := hA.wf.disjointOf 0 x.1 _ _ _ _ hro (Ne.symm hz) hr0 hr
          have := of_decide_eq_true hdx
          omega
    · exact hx
    · exact hA.outer 0 _ _ hr0 hb (480 + i) (by omega) hx
    · exact unm_none hx hm

/-- **From S2's end** to the publication, with two threads, or inline to D2's end. -/
theorem start_step (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S) (hms : MemsetSpec rt Sr)
    (hA : AtB k σ0 T sc a (tb + addrOf inTaskDtpoffLabel) m0 c1038 (PEAt cold rt S σ0 T pool wp cell sc a k tb
    (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    Eventually (step1 Host.exe) (fun st2 ↦ (2 ≤ threadsOf cold T ∧ ∃ g', 0 < (g' 183).toNat ∧
        AtT k m0 c1066 (TailT cold rt S σ0 T pool wp cell sc a k tb m0 0) g' st2) ∨
      EndAt cold rt S σ0 T pool wp cell sc a k tb m0 st2) st := by
  have hS8 : 8 ≤ S := by omega
  have hA := At2.update hA (j := 91) (x := pubW m0) (by decide) (by decide) (by decide +kernel) (fun _ ↦ Iff.rfl)
      (pe_set91 hA.p)
  have hg : setG g 91 (pubW m0) 91 = pubW m0 := setG_eq
  generalize setG g 91 (pubW m0) = g at hA hg
  have h91 : g 91 = pubW m0 := hg
  have H := Tail.of_PE h hA.p h91
  have hA : AtT k m0 c1038T (PEAt cold rt S σ0 T pool wp cell sc a k tb (tb + addrOf inTaskDtpoffLabel) m0) g st :=
      ((At2.toT rfl hA).addWords fun w hw i hi ↦
        pub_word h hS8 (A := c1038) hA rfl (by decide) (by decide) (by decide +kernel) h91 w hw i hi).addAlias alC fun q
            r z hq ↦ by
    simp only [alC, List.lookup] at hq
    split at hq
    · rename_i he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hq)
      rw [eq_of_beq he]
      show addrOf ".LCPI325_1" = g 165 + BitVec.ofInt 64 0
      rw [H.base.con1, ProverX64V3Clmul.Trace.add_ofInt_zero]
    · cases hq
  have hn := rest_le (st := st) H
  refine AtT.walkB hp hA start_ok hA.pc hA.m fun lf hc hlf st' hl ↦ ?_
  unfold chkS at hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc
  obtain ⟨ho, hc⟩ := hc
  have hz := z_eval (E := c1038T.envAt k g st.data) (n := (g 183).toNat) (self_ofNat _) (by omega)
  rcases hlf with ⟨i, h', hs, hp', -⟩ | ⟨t', h', h2, h3⟩ | ⟨t', l, h', -⟩
  · cases hp'
  · rcases hc with (⟨hs, hcn⟩ | ⟨⟨hs, hcn⟩, hg⟩) | ⟨⟨hs, hfw⟩, hcn⟩
    · have hi : t'.e.B.i = 1552 := by rw [h'] at hs; exact Stop.at.inj hs
      rw [hi] at h2
      obtain rfl := Option.some.inj h2
      have := edge_step h hS8 hA rfl H (Nat.zero_le _) ho h' rfl ⟨rfl, rfl, rfl, rfl⟩ h3 hl
      have hv := mem_of_allOf hl.2.1 (List.contains_iff_mem.1 hcn)
      rw [hz, decide_eq_true_eq] at hv
      refine .done _ (.inr ⟨_, this.imp (this.p.1.done h ?_)⟩)
      rw [this.p.2.1 183 (by omega)]
      omega
    · have hi : t'.e.B.i = 1186 := by rw [h'] at hs; exact Stop.at.inj hs
      rw [hi] at h2
      obtain rfl := Option.some.inj h2
      have := edge_step h hS8 hA rfl H (Nat.zero_le _) ho h' rfl ⟨rfl, rfl, rfl, rfl⟩ h3 hl
      have hv := mem_of_allOf hl.2.1 (List.contains_iff_mem.1 hcn)
      rw [hz, decide_eq_false_iff_not] at hv
      have e183 := this.p.2.1 183 (by omega)
      refine (loop_run hp h hSr hms _ 0 _ _ (Nat.lt_succ_self _) (this.imp ⟨this.p.1, gOf_some hg, ?_,
          Nat.zero_le _⟩)).mono fun _ hx ↦ .inr hx
      rw [e183]
      unfold nT
      omega
    · have hi : t'.e.B.i = 1066 := by rw [h'] at hs; exact Stop.at.inj hs
      rw [hi] at h2
      obtain rfl := Option.some.inj h2
      have := edge_step h hS8 hA rfl H (Nat.zero_le _) ho h' rfl ⟨rfl, rfl, rfl, rfl⟩ h3 hl
      have hv := one_eval (mem_of_allOf hl.2.1 (List.contains_iff_mem.1 hcn))
      have ht := H.base.counts
      have hf := mem_of_allOf hl.2.1 (List.contains_iff_mem.1 hfw)
      rw [few_eval (E := c1038T.envAt k g st.data) (n := (g 183).toNat) (self_ofNat _) (by omega),
          decide_eq_false_iff_not] at hf
      refine .done _ (.inl ⟨?_, _, by rw [this.p.2.1 183 (by omega)]; omega, this.imp this.p.1⟩)
      have hv : 2 ≤ (g 85).toNat + (g 84).toNat := hv
      omega
  · rcases hc with (⟨hs, -⟩ | ⟨⟨hs, -⟩, -⟩) | ⟨⟨hs, -⟩, -⟩ <;> rw [hs] at h' <;> rcases h' with h' | h' <;> cases h'

end

end

#guard_axioms ProverAsm.Layout.X64.Build.D2.start_step

end ProverAsm.Layout.X64.Build.D2
