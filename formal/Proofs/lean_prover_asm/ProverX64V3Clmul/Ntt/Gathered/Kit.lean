module

public import ProverX64V3Clmul.Ntt.Gathered.Iface

/-!
# `GatheredPass::run`'s task closure: an edge, a call, the loads

- `rsL`, `regions_rsG`: the regions of a cut over `rsG`; `Ok.rsL_own`: each of their bytes is the claim's own.
- `Ld x env`: what the environment's loads give (`Ok.ld`): the pass's words, the window's header, its words'
  address.
- `Ok.edge`: **a walk's leaf at a cut**: from the claim at `A`, a leaf whose edge `edgeOk2` checks is at `B`, the
  claim's bytes carried over the walk (it writes only the frame below the saved registers).
- `Ok.callee`: **a call leaf** of a callee that changes only its stack below the frame and bytes of the lines and
  the window (`memcpy`, `run_layers`, `Stage::fill`, the closures of `run_layers`): at `B` with the same ghosts.
-/

namespace ProverX64V3Clmul.Ntt.Gathered

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Commit.TransformJobs
open LeanVM.Parameters ProverAsm.Model.Ntt
open ProverX64V3Clmul.Ntt (RtIn)
open ProverX64V3Clmul.Ntt.HandOver (inRange_base inRange_add' inRange_one load_usize add_ofNat_zero ofNat_toNat')

set_option Elab.async false

@[expose] public section

/-- A number as a 64-bit word. -/
local notation "w64 " n:max => BitVec.ofNat 64 n

/-- **An edge between two cuts of the body**, checked: from a leaf's state `S` at directive `i`, `σ` giving ghosts from
`26` on. -/
def edgeB (σ : List (Nat × Sym)) (A B : Cut2) (i : Nat) (S : SState) : Bool :=
  edgeOk2 σ A B 9 S [(0, 0, 560)] &&
    (decide (A.rs = rsG) && decide (B.rs = rsG) && decide (B.aliases = aliasesG) &&
      B.bounds.all (fun q ↦ decide (q = (.load 4 0 8, 4))) &&
      decide (B.i = i) && σ.all (fun q ↦ decide (26 ≤ q.1)) &&
      (A.dirty ++ [(0, 0, 560)]).all (covered σ [] A B))

/-- **A call between two cuts of the body**, checked: from a call's leaf `S` returning at directive `i`. -/
def callB (σ : List (Nat × Sym)) (A B : Cut2) (i : Nat) (S : SState) : Bool :=
  callOk2 σ [] [] A B 9 S [(0, 0, 560)] [(0, 0, 48)] [] &&
    (decide (A.rs = rsG) && decide (B.rs = rsG) && decide (B.aliases = aliasesG) &&
      B.bounds.all (fun q ↦ decide (q = (.load 4 0 8, 4))) &&
      decide (B.i = i) && σ.all (fun q ↦ decide (26 ≤ q.1)) &&
      [(0, 0, 560)].all (fun q ↦ decide (q.1 = 0 ∧ q.2.2 ≤ 560)) &&
      (A.dirty ++ [(0, 0, 560)] ++ [(0, 0, 48)]).all (covered σ [] A B))

/-- The frame's word at `o` is `v` in the leaf's state. -/
def wordB (S : SState) (o : Nat) (v : Sym) : Bool :=
  (List.range 8).all fun u ↦ findWrite 0 (o + u) S.mem == some (v, u)

namespace GCtx

variable (x : GCtx)

/-- The regions of a cut over `rsG`. -/
def rsL [Kraken.Labels] : List (BitVec 64 × Nat) :=
  [(x.fb, 568), (x.env, 32), (gotAddr "memcpy", 8), (gotAddr "memset", 8), (x.pass, 193), (x.cell0, 40), (x.win, 32),
    (x.basep, 8), (addrOf ".LJTI627_0", 16)]

/-- **What the loads give**: a word of the pass, the window's header, the window's words' address. -/
structure Ld [Kraken.Labels] (env : Env) : Prop where
  pass : ∀ v ∈ gpassWords x.gp x.src x.stream, env.load 4 v.1 8 = w64 v.2
  w : env.load 7 0 8 = x.w
  winN : env.load 6 16 8 = w64 x.n
  winF : env.load 6 24 8 = w64 x.gp.firstRow
  n64 : x.n < 2 ^ 64
  f64 : x.gp.firstRow < 2 ^ 64
  tag : (env.load 4 0 8).toNat < 4
  words : ∀ v ∈ gpassWords x.gp x.src x.stream, v.2 < 2 ^ 64

end GCtx

end

public section

theorem wi_edge {σ : List (Nat × Sym)} {A B : Cut2} {p : Nat} {S : SState} {lim : List (Nat × Nat × Nat)}
    (h : edgeOk2 σ A B p S lim = true) : writesWithin S lim = true := by
  simp only [edgeOk2, Bool.and_eq_true] at h
  exact h.1.1.2

theorem wi_call {σ : List (Nat × Sym)} {res : List (Reg64 × Nat)} {resM : List (Nat × Nat × Nat)} {A B : Cut2} {p : Nat}
    {S : SState} {lim clim cp : List (Nat × Nat × Nat)} (h : callOk2 σ res resM A B p S lim clim cp = true) :
    writesWithin S lim = true := by
  simp only [callOk2, Bool.and_eq_true] at h
  exact h.1.1.1.1.2

theorem gOf_none [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {j : Nat} (h : σ.lookup j = none) :
    gOf σ env j = env.vars j := by
  simp only [gOf, sv, h, Option.getD_none]
  rfl

namespace GCtx

section
variable {x : GCtx} [Kraken.Labels]

theorem Gh.congr {g g' : Nat → BitVec 64} (h : x.Gh g) (he : ∀ i < 26, g' i = g i) : x.Gh g' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨by rwa [he _ (by decide)], by rwa [he _ (by decide)], by rwa [he _ (by decide)], by rwa [he _ (by decide)],
    by rwa [he _ (by decide)], by rwa [he _ (by decide)], by rwa [he _ (by decide)], by rwa [he _ (by decide)],
    by rwa [he _ (by decide)]⟩

/-- Ghosts from `26` on set: the regions' stay. -/
theorem Gh.gOf {g : Nat → BitVec 64} (h : x.Gh g) {σ : List (Nat × Sym)} (hσ : σ.all (fun q ↦ decide (26 ≤ q.1)) = true)
    {env : Env} (henv : env.vars = g) : x.Gh (Cfg.gOf σ env) :=
  h.congr fun i hi ↦ by
    rw [gOf_none, henv]
    rw [List.lookup_eq_none_iff]
    intro q hq
    have := of_decide_eq_true (List.all_eq_true.mp hσ q hq)
    have hne : i ≠ q.1 := by omega
    simpa using hne

theorem regions_rsG {c : Cut2} (hc : c.rs = rsG) {g : Nat → BitVec 64} (h : x.Gh g) : c.regions g = x.rsL := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  simp only [Cut.regions, hc, rsG, rs0, rsL, List.map_cons, List.map_nil, List.cons_append, List.nil_append, h1, h2,
    h3, h4, h5, h6, h7, h8, h9]

theorem base_rsG {k : Nat} [Host] {c : Cut2} (hc : c.rs = rsG) {g : Nat → BitVec 64} (h : x.Gh g) (d : MachineData)
    {r : Nat} {b : BitVec 64} {n : Nat} (hr : x.rsL[r]? = some (b, n)) : (c.envAt k g d).base r = b :=
  Env.base_eq (n := n) (by rw [show (c.envAt k g d).regions = c.regions g from rfl, regions_rsG hc h]; exact hr)

end

section
variable [Host] {x : GCtx} (hx : x.Ok)
include hx

/-- **The loads.** -/
theorem Ok.ld {D : Nat → Nat → Prop} {l : BitVec 64 × Nat} {len f : Nat} {k : Nat} {c : Cut2} (hc : c.rs = rsG)
    {g : Nat → BitVec 64} (hg : x.Gh g) {d : MachineData} (h : x.RunG D l len f d) : x.Ld (c.envAt k g d) := by
  obtain ⟨⟨-, -, -, -, eb, hws, -, -, ⟨-, -, w16, w24, -⟩⟩, -⟩ := hx.runG_inv h
  have b4 := base_rsG (k := k) hc hg d (r := 4) rfl
  have b6 := base_rsG (k := k) hc hg d (r := 6) rfl
  have b7 := base_rsG (k := k) hc hg d (r := 7) rfl
  refine ⟨fun v hv ↦ load_usize (by rw [b4]; exact hws v hv),
    (load_usize (by rw [b7, add_ofNat_zero]; exact eb)).trans (ofNat_toNat' _), load_usize (by rw [b6]; exact w16),
    load_usize (by rw [b6]; exact w24), w16.1, w24.1, ?_, fun v hv ↦ (hws v hv).1⟩
  rw [show (c.envAt k g d).load 4 0 8 = _ from load_usize (by rw [b4]; exact hws (0, x.src.tag) (by simp [gpassWords]))]
  have h4 : x.src.tag < 4 := by unfold GSrc.tag; split <;> decide
  show x.src.tag % 2 ^ 64 < 4
  omega

omit hx in
/-- **The aliases of a cut over `rsG`.** -/
theorem aliases {k : Nat} {c : Cut2} (hc : c.rs = rsG) {g : Nat → BitVec 64} (hg : x.Gh g) {d : MachineData}
    (hI : x.Inv d.dmem) : ∀ q ∈ aliasesG, q.1.eval (c.envAt k g d) =
      (c.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  obtain ⟨⟨e0, e8, -, e24, -⟩, -⟩ := hI
  have b1 := base_rsG (k := k) hc hg d (r := 1) rfl
  have b4 := base_rsG (k := k) hc hg d (r := 4) rfl
  have b5 := base_rsG (k := k) hc hg d (r := 5) rfl
  have b6 := base_rsG (k := k) hc hg d (r := 6) rfl
  have b7 := base_rsG (k := k) hc hg d (r := 7) rfl
  have z : ∀ a : BitVec 64, a + BitVec.ofInt 64 0 = a := fun a ↦ BitVec.add_zero a
  obtain ⟨-, -, -, -, g20, g21, g23, g24, -⟩ := hg
  intro q hq
  simp only [aliasesG, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [z]
  · exact g20.trans b4.symm
  · exact ((load_usize (by rw [b1, add_ofNat_zero]; exact e0)).trans (ofNat_toNat' _)).trans b4.symm
  · exact g21.trans b5.symm
  · exact g23.trans b6.symm
  · exact ((load_usize (by rw [b1]; exact e8)).trans (ofNat_toNat' _)).trans b6.symm
  · exact g24.trans b7.symm
  · exact ((load_usize (by rw [b1]; exact e24)).trans (ofNat_toNat' _)).trans b7.symm

/-- **The bound on the source's tag**, the only one a cut has. -/
theorem Ok.bounds {D : Nat → Nat → Prop} {l : BitVec 64 × Nat} {len f : Nat} {k : Nat} {c : Cut2} (hc : c.rs = rsG)
    {g : Nat → BitVec 64} (hg : x.Gh g) {d : MachineData} (h : x.RunG D l len f d)
    (hb : c.bounds.all (fun q ↦ decide (q = (.load 4 0 8, 4))) = true) :
    ∀ q ∈ c.bounds, (q.1.eval (c.envAt k g d)).toNat < q.2 := fun q hq ↦ by
  rw [of_decide_eq_true (List.all_eq_true.mp hb q hq)]
  exact (hx.ld hc hg h).tag

/-- A range of the frame below the saved registers is the claim's stack. -/
theorem Ok.lim_stack {k : Nat} {c : Cut2} (hc : c.rs = rsG) {g : Nat → BitVec 64} (hg : x.Gh g) {d : MachineData}
    {lim : List (Nat × Nat × Nat)} (hl : lim.all (fun q ↦ decide (q.1 = 0 ∧ q.2.2 ≤ 560)) = true) {a : BitVec 64}
    (h : InLim (c.envAt k g d) lim a) : scratch x.m0 x.S a := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  obtain ⟨hq0, hq2⟩ := of_decide_eq_true (List.all_eq_true.mp hl q hq)
  rw [show (c.envAt k g d).regions = c.regions g from rfl, regions_rsG hc hg, hq0] at hb
  obtain ⟨rfl, -⟩ : x.fb = b ∧ 568 = sz := by simpa [rsL] using hb
  have := hx.fb_toNat; have := hx.rsp_lt; have := hx.S_le; have := hx.sc
  rw [hx.scratch_iff]
  omega

/-- **A walk that writes the frame keeps the claim.** -/
theorem Ok.runG_walk {D : Nat → Nat → Prop} {l : BitVec 64 × Nat} {len f : Nat} {k : Nat} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH A P g st) (hAr : A.rs = rsG) (hg : x.Gh g) (hrun : x.RunG D l len f st.data)
    {S : SState} {d : MachineData} (hm : Match (A.envAt k g st.data) S d) {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim = true) (hl : lim.all (fun q ↦ decide (q.1 = 0 ∧ q.2.2 ≤ 560)) = true) :
    x.RunG D l len f d :=
  hx.runG_stack hrun (hm.kept_ro hA.wf) (hm.sameOutside_within hA.wf hw) (fun _ h ↦ .inl (hx.lim_stack hAr hg hl h))
    (hm.df.trans hrun.df)

/-- **An edge between two cuts of the body.** -/
theorem Ok.edge {D : Nat → Nat → Prop} {l : BitVec 64 × Nat} {len f : Nat} {k : Nat} {A B : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH A P g st) (hg : x.Gh g) (hrun : x.RunG D l len f st.data) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k st' (.at i))
    {σ : List (Nat × Sym)} (hok : edgeOk2 σ A B 9 S [(0, 0, 560)] = true)
    (hs : (decide (A.rs = rsG) && decide (B.rs = rsG) && decide (B.aliases = aliasesG) &&
      B.bounds.all (fun q ↦ decide (q = (.load 4 0 8, 4))) &&
      decide (B.i = i) && σ.all (fun q ↦ decide (26 ≤ q.1)) &&
      (A.dirty ++ [(0, 0, 560)]).all (covered σ [] A B)) = true)
    (hP : x.Gh (gOf σ (A.envAt k g st.data)) → x.RunG D l len f st'.data →
      P' (gOf σ (A.envAt k g st.data)) st'.data) :
    At2 k x.m0 fsz x.Out NoH B P' (gOf σ (A.envAt k g st.data)) st' := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨hAr, hBr⟩, hBa⟩, hBb⟩, rfl⟩, hσ⟩, hcov⟩ := hs
  have hrun' := hx.runG_walk hA hAr hg hrun hm (wi_edge hok) (by decide)
  have hg' : x.Gh (gOf σ (A.envAt k g st.data)) := hg.gOf hσ rfl
  exact hA.next hm hpc hok (fresh2_none (by rw [hBr]; decide))
    (by rw [hBa]; exact aliases hBr hg' (hx.runG_inv hrun')) (hx.bounds hBr hg' hrun' hBb)
    (covered_cov (ex := []) (fun _ _ ↦ rfl) hcov (fun _ h ↦ h)) (hP hg' hrun')

/-- **An edge between two cuts of the body** that `edgeB` checks. -/
theorem Ok.edgeB {D : Nat → Nat → Prop} {l : BitVec 64 × Nat} {len f : Nat} {k : Nat} {A B : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH A P g st) (hg : x.Gh g) (hrun : x.RunG D l len f st.data) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) {i : Nat} (hpc : Stop.Ok (A.envAt k g st.data) k st' (.at i))
    {σ : List (Nat × Sym)} (hok : Gathered.edgeB σ A B i S = true)
    (hP : x.Gh (gOf σ (A.envAt k g st.data)) → x.RunG D l len f st'.data →
      P' (gOf σ (A.envAt k g st.data)) st'.data) :
    ∃ g', At2 k x.m0 fsz x.Out NoH B P' g' st' := by
  unfold Gathered.edgeB at hok
  rw [Bool.and_eq_true] at hok
  exact ⟨_, hx.edge hA hg hrun hm hpc hok.1 hok.2 hP⟩

/-! ## Outer memory -/

omit hx in
/-- **Each byte of the regions is the claim's own.** -/
theorem rsL_own {r : Nat} {b : BitVec 64} {n : Nat} (hr : x.rsL[r]? = some (b, n)) : ∀ i < n,
    x.Own (b + BitVec.ofNat 64 i) := by
  intro i hi
  have hj : ∀ q ∈ x.rsI, q.1 = b → n ≤ q.2 → x.Own (b + BitVec.ofNat 64 i) := fun q hq e hn ↦
    .inr (.inr (.inr (.inr ⟨q, hq, by rw [e]; exact inRange_add' (Nat.lt_of_lt_of_le hi hn)⟩)))
  have m0 : ∀ q ∈ [(x.env, 32), (x.pass, 193), (x.win, windowHdrBytes), (x.basep, 8)], q ∈ x.rsI := fun q hq ↦ by
    unfold GArgs.rsI ProverX64V3Clmul.Ntt.Transform.gaInvR
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hq)))
  rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | r <;>
    simp only [rsL, List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil, Option.some.injEq,
      Prod.mk.injEq, reduceCtorEq] at hr
  · obtain ⟨rfl, rfl⟩ := hr; exact .inl (inRange_add' hi)
  · obtain ⟨rfl, rfl⟩ := hr; exact hj _ (m0 (x.env, 32) (by simp)) rfl le_rfl
  · obtain ⟨rfl, rfl⟩ := hr; exact .inr (.inl (inRange_add' hi))
  · obtain ⟨rfl, rfl⟩ := hr; exact .inr (.inr (.inl (inRange_add' hi)))
  · obtain ⟨rfl, rfl⟩ := hr; exact hj _ (m0 (x.pass, 193) (by simp)) rfl le_rfl
  · obtain ⟨rfl, rfl⟩ := hr; exact .inr (.inr (.inr (.inl (inRange_add' hi))))
  · obtain ⟨rfl, rfl⟩ := hr; exact hj _ (m0 (x.win, windowHdrBytes) (by simp)) rfl (show 32 ≤ windowHdrBytes by decide)
  · obtain ⟨rfl, rfl⟩ := hr; exact hj _ (m0 (x.basep, 8) (by simp)) rfl le_rfl
  · obtain ⟨rfl, rfl⟩ := hr
    refine hj (addrOf gatheredJt.1, gatheredJt.2.length) ?_ rfl (by simp [gatheredJt, gatheredArms])
    unfold GArgs.rsI ProverX64V3Clmul.Ntt.Transform.gaInvR
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
    unfold tableRegions gatheredTables
    exact List.mem_map.mpr ⟨gatheredJt, List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl⟩

/-- A byte of the window is outer memory. -/
theorem Ok.win_out {p : BitVec 64} (hp : InRange x.w (8 * x.len) p) : x.Out p := by
  rintro (h | h | h | h | h)
  · exact hx.win_stack hp (hx.frame_stack h)
  · obtain ⟨e, hl⟩ := inRange_base h
    exact hx.rs_got (win_rs hp) memcpy_mem hl e
  · obtain ⟨e, hl⟩ := inRange_base h
    exact hx.rs_got (win_rs hp) memset_mem hl e
  · exact hx.cell_rs h (win_rs hp)
  · exact hx.win_rsI hp h

/-- A byte of the lines is outer memory. -/
theorem Ok.line_out {l : BitVec 64 × Nat} {len f : Nat} {d : MachineData} (h : RtIn x.scr d l len f) {p : BitVec 64}
    (hp : InRange (lineBlock l).1 (lineBlock l).2 p) : x.Out p := by
  obtain ⟨h1, -, h3⟩ := hx.line_rt h hp
  rintro (h' | h' | h' | h' | h')
  · exact hx.stack_rtMem (hx.frame_stack h') h1
  · obtain ⟨e, hl⟩ := inRange_base h'
    exact h3 _ memcpy_mem _ hl (inRange_one.mpr e)
  · obtain ⟨e, hl⟩ := inRange_base h'
    exact h3 _ memset_mem _ hl (inRange_one.mpr e)
  · exact hx.cell_rtMem h' h1
  · exact hx.rsI_rtMem h' h1

/-- **A byte of the claim's stack off the frame** is outer memory. -/
theorem Ok.stack_out {p : BitVec 64} (hs : scratchRet x.m0 x.S p) (hf : ¬ InRange x.fb 568 p) : x.Out p := by
  rintro (h | h | h | h | h)
  · exact hf h
  · obtain ⟨e, hl⟩ := inRange_base h
    exact hx.stack_got hs memcpy_mem hl e
  · obtain ⟨e, hl⟩ := inRange_base h
    exact hx.stack_got hs memset_mem hl e
  · exact hx.cell_stack h hs
  · exact hx.rsI_stack h hs

/-- **A callee's stack**, entered `n ≤ 560` bytes below the entry's RSP. -/
theorem Ok.callee_stk {d : MachineData} {n Sc : Nat} (hrsp : rspOf d = rspOf x.m0 - BitVec.ofNat 64 n)
    (hn : Sc + n ≤ x.S) {p : BitVec 64} (hp : scratch d Sc p) :
    scratch x.m0 x.S p ∧ (rspOf x.m0).toNat - n - Sc ≤ p.toNat ∧ p.toNat < (rspOf x.m0).toNat - n := by
  have hS := hx.S_le; have hr := hx.rsp_lt
  have hSc : Sc < 2 ^ 64 := by omega
  have e1 : (rspOf d).toNat = (rspOf x.m0).toNat - n := by rw [hrsp]; exact hx.rsp_sub (by omega)
  have e2 : (rspOf d - BitVec.ofNat 64 Sc).toNat = (rspOf x.m0).toNat - n - Sc := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hSc, e1]
    omega
  unfold scratch at hp
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), e2] at hp
  exact ⟨hx.scratch_iff.mpr ⟨by omega, by omega⟩, hp.1, by omega⟩

omit hx in
/-- **A call leaf of a callee without the runtime**: `Sm` bytes of stack from `n` below the entry's RSP (`512` for a
call from the frame, `560` for `run_layers`), its writes off its stack bytes `T` of the lines and the window. The
claim's bytes after the call: by `hW` its window's cells (`D'`). -/
theorem Ok.callee (hx : x.Ok) {D D' : Nat → Nat → Prop} {l : BitVec 64 × Nat} {len f : Nat} {k : Nat} {A B : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH A P g st) (hg : x.Gh g) (hrun : x.RunG D l len f st.data) {S : SState}
    {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat} {lb : Label}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call lb i)) {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 σ [] [] A B 9 S lim [(0, 0, 48)] [] = true)
    (hs : (decide (A.rs = rsG) && decide (B.rs = rsG) && decide (B.aliases = aliasesG) &&
      B.bounds.all (fun q ↦ decide (q = (.load 4 0 8, 4))) &&
      decide (B.i = i) && σ.all (fun q ↦ decide (26 ≤ q.1)) && lim.all (fun q ↦ decide (q.1 = 0 ∧ q.2.2 ≤ 560)) &&
      (A.dirty ++ lim ++ [(0, 0, 48)]).all (covered σ [] A B)) = true)
    {n Sm : Nat} (hn : 512 ≤ n) (hSm : Sm + n ≤ x.S) (hrsp : rspOf st1.data = rspOf x.m0 - BitVec.ofNat 64 n)
    {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop}
    (hspec : SpecOrStop (Kraken.Labels.label! lb) Pc Qc) (hPc : x.RunG D l len f st1.data → Pc st1.data)
    {T : BitVec 64 → Prop} (hT : ∀ p, T p → InRange (lineBlock l).1 (lineBlock l).2 p ∨ InRange x.w (8 * x.len) p)
    (hQ : ∀ d, Qc st1.data d → x.RunG D l len f st1.data → SameOutside st1.data.dmem d.dmem
      (fun p ↦ T p ∨ scratch st1.data Sm p) ∧ Saved st1.data d ∧ d.df = false ∧
      (x.Win D st1.data.dmem → x.Win D' d.dmem) ∧
      (x.Gh (gOf σ (A.envAt k g st.data)) → x.RunG D' l len f d → P' (gOf σ (A.envAt k g st.data)) d)) :
    Eventually (step1 Host.exe) (fun s ↦ (∃ g', At2 k x.m0 fsz x.Out NoH B P' g' s) ∨ AtStop s) st1 := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨⟨⟨⟨⟨hAr, hBr⟩, hBa⟩, hBb⟩, hi⟩, hσ⟩, hl⟩, hcov⟩ := hs
  have hrun1 := hx.runG_walk hA hAr hg hrun hm (wi_call hok) hl
  have hg' : x.Gh (gOf σ (A.envAt k g st.data)) := hg.gOf hσ rfl
  have hfb := hx.fb_toNat; have hS := hx.S_le; have hrl := hx.rsp_lt; have hsc := hx.sc
  have hreg : (A.envAt k g st.data).regions = x.rsL := regions_rsG hAr hg
  unfold SpecOrStop at hspec
  -- a byte of the callee's stack is the frame's below `48` or outer memory
  have stk : ∀ a, scratch st1.data Sm a → InLim (A.envAt k g st.data) [(0, 0, 48)] a ∨ x.Out a := fun a ha ↦ by
    obtain ⟨h1, h2, h3⟩ := hx.callee_stk hrsp hSm ha
    by_cases hf : InRange x.fb 568 a
    · rw [hx.frame_iff] at hf
      exact .inl ⟨(0, 0, 48), List.mem_singleton.mpr rfl, x.fb, 568, by rw [hreg]; rfl,
        show x.fb.toNat + 0 ≤ a.toNat by omega, show a.toNat < x.fb.toNat + 48 by omega⟩
    · exact .inr (hx.stack_out (hx.scratch_ret h1) hf)
  have tOut : ∀ a, T a → x.Out a := fun a ha ↦ (hT a ha).elim (hx.line_out hrun1.rtIn) hx.win_out
  refine (At2.callS (Stp := AtStop) (H' := NoH) hA hm hpc hspec (hPc hrun1) hi hok
    (Rc := fun a ↦ T a ∨ (scratch st1.data Sm a ∧ x.Out a)) fun st2 hq ↦ ?_).mono
    fun st' h ↦ h.imp (fun h ↦ ⟨_, h⟩) id
  obtain ⟨hso, hsv, hdf, hwin, hP⟩ := hQ _ hq hrun1
  have hrun2 : x.RunG D' l len f st2.data := hx.runG_step hrun1 hsv.2 hso (fun p hp ↦ hp.elim
    (fun h ↦ .inr (hT p h)) fun h ↦ .inl (hx.callee_stk hrsp hSm h).1) (hwin hrun1.win) hdf
  have hgC : gC σ [] [] (A.envAt k g st.data) st2.data = gOf σ (A.envAt k g st.data) := rfl
  rw [hgC]
  refine ⟨⟨hso.mono fun a h ↦ ?_, fun a h ↦ .inl (h.elim (tOut a) (·.2)), fun r b n hr i hi hrc ↦ ?_, hsv.2, hsv.1⟩,
    fun c hc ↦ absurd hc List.not_mem_nil, fresh2_none (by rw [hBr]; decide),
    by rw [hBa]; exact aliases hBr hg' (hx.runG_inv hrun2), hx.bounds hBr hg' hrun2 hBb, fun a h ↦ ?_, hP hg' hrun2⟩
  · rcases h with h | h
    · exact .inr (.inl (.inl h))
    · rcases stk a h with h' | h'
      · exact .inl h'
      · exact .inr (.inl (.inr ⟨h, h'⟩))
  · rw [hreg] at hr
    exact (hrc.elim (tOut _) (·.2)) (rsL_own hr i hi)
  · rcases covered_cov (H' := fun _ ↦ False) (gC_gok σ [] [] (A.envAt k g st.data) st2.data) hcov
      (fun _ h ↦ h) a h with h | h
    · exact .inl h
    · exact h.elim

/-- **A call between two cuts of the body** that `callB` checks. -/
theorem Ok.calleeB {D D' : Nat → Nat → Prop} {l : BitVec 64 × Nat} {len f : Nat} {k : Nat} {A B : Cut2}
    {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 fsz x.Out NoH A P g st) (hg : x.Gh g) (hrun : x.RunG D l len f st.data) {S : SState}
    {st1 : MachineState} (hm : Match (A.envAt k g st.data) S st1.data) {i : Nat} {lb : Label}
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call lb i)) {σ : List (Nat × Sym)}
    (hok : callB σ A B i S = true)
    {n Sm : Nat} (hn : 512 ≤ n) (hSm : Sm + n ≤ x.S) (hrsp : rspOf st1.data = rspOf x.m0 - BitVec.ofNat 64 n)
    {Pc : MachineData → Prop} {Qc : MachineData → MachineData → Prop}
    (hspec : SpecOrStop (Kraken.Labels.label! lb) Pc Qc) (hPc : x.RunG D l len f st1.data → Pc st1.data)
    {T : BitVec 64 → Prop} (hT : ∀ p, T p → InRange (lineBlock l).1 (lineBlock l).2 p ∨ InRange x.w (8 * x.len) p)
    (hQ : ∀ d, Qc st1.data d → x.RunG D l len f st1.data → SameOutside st1.data.dmem d.dmem
      (fun p ↦ T p ∨ scratch st1.data Sm p) ∧ Saved st1.data d ∧ d.df = false ∧
      (x.Win D st1.data.dmem → x.Win D' d.dmem) ∧
      (x.Gh (gOf σ (A.envAt k g st.data)) → x.RunG D' l len f d → P' (gOf σ (A.envAt k g st.data)) d)) :
    Eventually (step1 Host.exe) (fun s ↦ (∃ g', At2 k x.m0 fsz x.Out NoH B P' g' s) ∨ AtStop s) st1 := by
  unfold callB at hok
  rw [Bool.and_eq_true] at hok
  exact hx.callee hA hg hrun hm hpc hok.1 hok.2 hn hSm hrsp hspec hPc hT hQ

end

end GCtx

end

end ProverX64V3Clmul.Ntt.Gathered
