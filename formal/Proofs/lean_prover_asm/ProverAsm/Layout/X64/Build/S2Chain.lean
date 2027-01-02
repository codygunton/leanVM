module

public import ProverAsm.Layout.X64.Build.S2Alloc
public import ProverAsm.Layout.X64.Build.S2AWalksL
public import ProverAsm.Layout.X64.Build.S2AWalksU

/-!
# `split_stack` (S2): the allocations' run

From `c578` to `c829`: the output words' `Vec` buffer not null (`c580`), the `36` output blocks (`cL k`, `cR k`), the
input words' `Vec` buffer (`c622`, `c625`) and the `27` input blocks (`cU j`), each `malloc`'s result null (a stop
at `handle_error`) or a block handed out along the fragment apart from those before it (`Blks`).

- `edgeStep`, `mallocStep`: a walk whose leaves are stops and one edge, or stops and one call of `malloc`;
- `fresh2S2`: a cut's new `Vec` buffer is `Fresh2`;
- the steps `c578_step` to `cU26_step`, and `c574_run`, from `c574` to `c829`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

/-! ## The facts -/

section

/-- `q`, the output words' `Vec` buffer and the first `k` output blocks. -/
def LO (a : BuildArgs) (g : Nat → BitVec 64) (k : Nat) : List (BitVec 64 × Nat) := L1 g ++ outs a g k

/-- **At `cL k`**: `q`, the steps' ghosts, the blocks so far. -/
def XL (σs : RtState) (m0 : MachineData) (a : BuildArgs) (k : Nat)
    (g : Nat → BitVec 64) (σ : RtState) (d : MachineData) : Prop :=
  XQ g ∧ StepsG a g ∧ Blks σs m0 (gbOf g) (LO a g k) σ d

/-- **At `cR k`**: `XL`'s, block `k`'s `malloc` returned. -/
def XR (σs : RtState) (m0 : MachineData) (a : BuildArgs) (k : Nat)
    (g : Nat → BitVec 64) (σ : RtState) (d : MachineData) : Prop :=
  XL σs m0 a k g σ d ∧ NewB σs m0 (gbOf g) (g (101 + k), 8 * stepsOf a) (LO a g k) σ d ∧ LiveApart σ d.dmem

/-- **At `c622`**: every output block, the input words' `Vec` buffer's `malloc` returned. -/
def X622 (σs : RtState) (m0 : MachineData) (a : BuildArgs)
    (g : Nat → BitVec 64) (σ : RtState) (d : MachineData) : Prop :=
  XL σs m0 a 36 g σ d ∧ NewB σs m0 (gbOf g) (g 99, 648) (LO a g 36) σ d ∧ LiveApart σ d.dmem

/-- `q`, the output words, the input words' `Vec` buffer and the first `j` input blocks. -/
def LU (a : BuildArgs) (g : Nat → BitVec 64) (j : Nat) : List (BitVec 64 × Nat) :=
  LO a g 36 ++ [(g 99, 648)] ++ ins a g j

/-- **At `c625`**: the input words' `Vec` buffer not null. -/
def X625 (σs : RtState) (m0 : MachineData) (a : BuildArgs)
    (g : Nat → BitVec 64) (σ : RtState) (d : MachineData) : Prop :=
  XQ g ∧ StepsG a g ∧ Blks σs m0 (gbOf g) (LU a g 0) σ d

/-- **At `cU j`**: the blocks so far, input block `j`'s `malloc` returned. -/
def XU (σs : RtState) (m0 : MachineData) (a : BuildArgs) (j : Nat)
    (g : Nat → BitVec 64) (σ : RtState) (d : MachineData) : Prop :=
  XQ g ∧ StepsG a g ∧ Blks σs m0 (gbOf g) (LU a g j) σ d ∧
    NewB σs m0 (gbOf g) (g (137 + j), 8 * stepsOf a) (LU a g j) σ d ∧ LiveApart σ d.dmem

/-- **At `c829`**: every block. -/
def X829 (σs : RtState) (m0 : MachineData) (a : BuildArgs)
    (g : Nat → BitVec 64) (σ : RtState) (d : MachineData) : Prop :=
  XQ g ∧ StepsG a g ∧ Blks σs m0 (gbOf g) (LU a g 27) σ d

theorem outs_succ (a : BuildArgs) (g : Nat → BitVec 64) (k : Nat) :
    outs a g (k + 1) = outs a g k ++ [(g (101 + k), 8 * stepsOf a)] := by
  simp [outs, List.range_succ]

theorem ins_succ (a : BuildArgs) (g : Nat → BitVec 64) (j : Nat) :
    ins a g (j + 1) = ins a g j ++ [(g (137 + j), 8 * stepsOf a)] := by
  simp [ins, List.range_succ]

theorem XQ.congr' {g g' : Nat → BitVec 64} (h : XQ g) (h42 : g' 42 = g 42) (h43 : g' 43 = g 43)
    (h94 : g' 94 = g 94) (h95 : g' 95 = g 95) : XQ g' := by
  unfold XQ QLen qLenV at *
  rw [h94, h95, h42, h43]
  exact h

theorem LO_congr {a : BuildArgs} {g g' : Nat → BitVec 64} {k : Nat} (h94 : g' 94 = g 94) (h95 : g' 95 = g 95)
    (h98 : g' 98 = g 98) (ho : ∀ w < k, g' (101 + w) = g (101 + w)) : LO a g' k = LO a g k := by
  unfold LO L1 qB
  rw [h94, h95, h98]
  exact congrArg _ (List.map_congr_left fun w hw => by rw [ho w (List.mem_range.mp hw)])

theorem LO_congr_lt {a : BuildArgs} {g g' : Nat → BitVec 64} {k : Nat} (he : ∀ j < 101 + k, g' j = g j) :
    LO a g' k = LO a g k :=
  LO_congr (he 94 (by omega)) (he 95 (by omega)) (he 98 (by omega)) fun w hw => he _ (by omega)

theorem LU_congr_lt {a : BuildArgs} {g g' : Nat → BitVec 64} {j : Nat} (he : ∀ i < 137 + j, g' i = g i) :
    LU a g' j = LU a g j := by
  unfold LU
  rw [LO_congr_lt fun i hi => he i (by omega), he 99 (by omega), ins_congr he]

end

/-! ## Two forms of walk -/

section
variable [Host] {k : Nat} {rt₀ rt : Runtime} {S Sr : Nat} {σs : RtState} {T : Nat} {cold : Option Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {Stp : MachineState → Prop} [StopOk Stp a]

omit [StopOk Stp a] in
/-- **A walk of stops and one edge** to `B`, its leaves `leafA`'s: a failed allocation comes with the null check
`nul` taken (`NullG`). -/
theorem edgeStepC [PanicOk Stp a] (hp : NativeRustcX64.Sym.PlacedBut 1856 code k)
    (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) {A B : Cut2}
    {tgt : Nat → Option Cut2} {res : Nat} {o i o' i' : Bool} (hAr : A.rs = rsS2 o i) (hAd : A.dirty = dirtyS2 o i)
    (hAa : A.aliases = aliasD) (hBr : B.rs = rsS2 o' i') (hBb : B.bounds = boundsD) (hBa : B.aliases = aliasD)
    (hw : walkOkS A tgt res = true) (htgt : tgt B.i = some B)
    {nul : Option Nat} {rf : List (SBool × Bool) → Bool} {chk : List (Nat × Sym) → List (SBool × Bool) → SState → Bool}
    (hf : walkA A (leafP nul rf (.at B.i) B [] chk) = true) (hBi : stopSites.contains B.i = false)
    {X X' : (Nat → BitVec 64) → RtState → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP cold rt S σs T pool wp cell sc a k tb m0 A X g st)
    (hrf : ∀ cs, rf cs = true → CondsOk (A.envAt k g st.data) cs → StopFacts a → False)
    (hb : ∀ σ, X g σ st.data → VecBlks σs m0 o i g σ st.data)
    (hfr : ∀ (lf : Leaf) (st1 : MachineState) σ, chk (σOfX [] B lf.S) lf.conds lf.S = true →
      CondsOk (A.envAt k g st.data) lf.conds → PastAt cold rt S σs T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel)
          m0 σ st1.data → X g σ st.data →
      KeepsB σs m0 σ σ st.data st1.data → Kept st.data.dmem st1.data.dmem →
      Fresh2 m0 st1.data (OutA (tb + addrOf inTaskDtpoffLabel) m0) B
        (gOf (σOfX [] B lf.S) (A.envAt k g st.data)) (pOf A B))
    (hX : ∀ (lf : Leaf) (st1 : MachineState) σ, chk (σOfX [] B lf.S) lf.conds lf.S = true →
      CondsOk (A.envAt k g st.data) lf.conds → PastAt cold rt S σs T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel)
          m0 σ st1.data → X g σ st.data →
      KeepsB σs m0 σ σ st.data st1.data → Kept st.data.dmem st1.data.dmem →
      X' (gOf (σOfX [] B lf.S) (A.envAt k g st.data)) σ st1.data)
    (hi : A.i ∉ (fenceS2).B := by first | decide +kernel | exact of_decide_eq_true rfl) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtP cold rt S σs T pool wp cell sc a k tb m0 B X' g st2) ∨ Stp st2 ∨ (FailStop st2 ∧ NullG nul g)) st := by
  refine walkS2 hp hA hw hf (fun lf hl hf st1 hh => ?_) hi
  rcases leafA_cases hf with hst | ⟨hstop, hchk⟩
  · exact (stop_leafAC (a := a) hp hA (by rw [hAr]; exact rsS2_0 _ _) hl (F := NullG nul g)
      (hst.imp_left fun h => ⟨h.1, nullIs_g (env := A.envAt k g st.data) hh.2.1 h.2⟩) hrf hh).mono
      fun _ h => .inr h
  obtain ⟨hm, hc, hpc⟩ := hh
  rcases leafOkS_cases hl with ⟨i, hs, hi, -⟩ | ⟨i, B', hs, hi, hB', hok, hcov⟩ | ⟨B', hs, -, -, -⟩
  · rw [hstop] at hs
    cases Stop.at.inj hs
    rw [hBi] at hi
    cases hi
  · have hj := hs.symm.trans hstop
    cases Stop.at.inj hj
    rw [htgt] at hB'
    cases hB'
    rw [hs] at hpc
    obtain ⟨hB0, hD, σ, hr, hbuf, hx⟩ := id hA.p
    obtain ⟨hr1, hkb, hk⟩ :=
      runS2_walk h hS8 hA hAr hAd hB0.1.2.2.2.1 hr hD hbuf (hb σ hx) hm (writes_of_edgeOk2 hok)
    exact .done _ (.inl ⟨_, edgeS2 h hS8 hAr hAd hAa hBr hBb hBa hA hb hm hpc hok hcov
      (hfr lf st1 σ hchk hc hr1 hx hkb hk) fun σ' hr' hx' hkb' hk' => hX lf st1 σ' hchk hc hr' hx' hkb' hk'⟩)
  · rw [hstop] at hs
    cases hs

/-- **A walk of stops and one edge** to `B`, its leaves `leafA`'s. -/
theorem edgeStep (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) {A B : Cut2}
    {tgt : Nat → Option Cut2} {res : Nat} {o i o' i' : Bool} (hAr : A.rs = rsS2 o i) (hAd : A.dirty = dirtyS2 o i)
    (hAa : A.aliases = aliasD) (hBr : B.rs = rsS2 o' i') (hBb : B.bounds = boundsD) (hBa : B.aliases = aliasD)
    (hw : walkOkS A tgt res = true) (htgt : tgt B.i = some B)
    {nul : Option Nat} {rf : List (SBool × Bool) → Bool} {chk : List (Nat × Sym) → List (SBool × Bool) → SState → Bool}
    (hf : walkA A (leafP nul rf (.at B.i) B [] chk) = true) (hBi : stopSites.contains B.i = false)
    {X X' : (Nat → BitVec 64) → RtState → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP cold rt S σs T pool wp cell sc a k tb m0 A X g st)
    (hrf : ∀ cs, rf cs = true → CondsOk (A.envAt k g st.data) cs → StopFacts a → False)
    (hb : ∀ σ, X g σ st.data → VecBlks σs m0 o i g σ st.data)
    (hfr : ∀ (lf : Leaf) (st1 : MachineState) σ, chk (σOfX [] B lf.S) lf.conds lf.S = true →
      CondsOk (A.envAt k g st.data) lf.conds → PastAt cold rt S σs T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel)
          m0 σ st1.data → X g σ st.data →
      KeepsB σs m0 σ σ st.data st1.data → Kept st.data.dmem st1.data.dmem →
      Fresh2 m0 st1.data (OutA (tb + addrOf inTaskDtpoffLabel) m0) B
        (gOf (σOfX [] B lf.S) (A.envAt k g st.data)) (pOf A B))
    (hX : ∀ (lf : Leaf) (st1 : MachineState) σ, chk (σOfX [] B lf.S) lf.conds lf.S = true →
      CondsOk (A.envAt k g st.data) lf.conds → PastAt cold rt S σs T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel)
          m0 σ st1.data → X g σ st.data →
      KeepsB σs m0 σ σ st.data st1.data → Kept st.data.dmem st1.data.dmem →
      X' (gOf (σOfX [] B lf.S) (A.envAt k g st.data)) σ st1.data)
    (hi : A.i ∉ (fenceS2).B := by first | decide +kernel | exact of_decide_eq_true rfl) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtP cold rt S σs T pool wp cell sc a k tb m0 B X' g st2) ∨ Stp st2) st :=
  (edgeStepC hp h hS8 hAr hAd hAa hBr hBb hBa hw htgt hf hBi hA hrf hb hfr hX hi).mono fun s h =>
    h.imp_right fun h => h.elim id fun h => StopOk.fail (a := a) s h.1

omit [StopOk Stp a] in
/-- **A walk of stops and one call of `malloc`** of `n > 0` bytes, returning at `B` with the call kept (`WithCall`),
its leaves `leafA`'s: a failed allocation comes with the null check `nul` taken (`NullG`). -/
theorem mallocStepC [PanicOk Stp a] (hp : NativeRustcX64.Sym.PlacedBut 1856 code k)
    (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S) (hmal : MallocSpec rt Sr) {A B : Cut2}
    {tgt : Nat → Option Cut2} {res : Nat} {o i o' i' : Bool} (hAr : A.rs = rsS2 o i) (hAd : A.dirty = dirtyS2 o i)
    (hAl : A.labels = labs1) (hAa : A.aliases = aliasD) (hBr : B.rs = rsS2 o' i') (hBb : B.bounds = boundsD)
    (hBa : B.aliases = aliasD) (hBi : B.i = A.ret) (hlen : B.rs.length ≤ A.rs.length) (hres : 93 ≤ res)
    (hw : walkOkS A tgt res = true) (htgt : tgt A.ret = some B)
    {nul : Option Nat} {rf : List (SBool × Bool) → Bool}
    {chk : List (Nat × Sym) → List (SBool × Bool) → SState → Bool} {rdi : Sym}
    (hf : walkA A (leafP nul rf (.call "malloc" A.ret) B [res] chk) = true)
    (hchk : ∀ σ cs S, chk σ cs S = true → σ = [] ∧ mallocA rdi S = true)
    {X X' : (Nat → BitVec 64) → RtState → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP cold rt S σs T pool wp cell sc a k tb m0 A X g st)
    (hrf : ∀ cs, rf cs = true → CondsOk (A.envAt k g st.data) cs → StopFacts a → False)
    (hb : ∀ σ, X g σ st.data → VecBlks σs m0 o i g σ st.data)
    {n : Nat} (hn : (rdi.eval (A.envAt k g st.data)).toNat = n) (hn0 : 0 < n)
    (hX : ∀ (lf : Leaf), chk (σOfX [res] B lf.S) lf.conds lf.S = true →
      CondsOk (A.envAt k g st.data) lf.conds → ∀ σ σ' (st2 : MachineState), X g σ st.data → PastAt cold rt S σs T pool
          wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ' st2.data →
      KeepsB σs m0 σ σ' st.data st2.data →
      LiveApart σ' st2.data.dmem → (∀ y ∈ σ.live, y ∈ σ'.live) →
      (reg st2.data .rax = 0 ∨
        (Blk σs m0 (gbOf g) (reg st2.data .rax, n) σ' st2.data ∧ (reg st2.data .rax, n) ∉ σ.live)) →
      X' (gC [] [(.rax, res)] [] (A.envAt k g st.data) st2.data) σ' st2.data)
    (hi : A.i ∉ (fenceS2).B := by first | decide +kernel | exact of_decide_eq_true rfl) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtP cold rt S σs T pool wp cell sc a k tb m0 B
        (WithCall Stp "malloc" (Host.addrOf (k + B.i)) res X') g st2) ∨ Stp st2 ∨
        (FailStop st2 ∧ NullG nul g)) st := by
  refine walkS2 hp hA hw hf (fun lf hl hf st1 hh => ?_) hi
  rcases leafA_cases hf with hst | ⟨hstop, hch⟩
  · exact (stop_leafAC (a := a) hp hA (by rw [hAr]; exact rsS2_0 _ _) hl (F := NullG nul g)
      (hst.imp_left fun h => ⟨h.1, nullIs_g (env := A.envAt k g st.data) hh.2.1 h.2⟩) hrf hh).mono
      fun _ h => .inr h
  obtain ⟨hm, hc, hpc⟩ := hh
  rcases leafOkS_cases hl with ⟨i, hs, -⟩ | ⟨i, B', hs, -⟩ | ⟨B', hs, hB', hok, hcov⟩
  · rw [hstop] at hs
    cases hs
  · rw [hstop] at hs
    cases hs
  · rw [htgt] at hB'
    cases hB'
    obtain ⟨hσ, hma⟩ := hchk _ _ _ hch
    obtain ⟨hrdi, hrsp⟩ := mallocA_regs hm hma
    rw [hs] at hpc
    by_cases hstp : Stp st1
    · exact .done _ (.inr (.inl hstp))
    have hcall : st1.pc = Kraken.label! "malloc" ∧ retOf st1.data = Host.addrOf (k + B.i) := by
      rw [hBi]
      exact hpc
    refine (mallocS2R h hSr hmal hAr hAd hAl hAa hBr hBb hBa hBi hlen hres hA hb hm hpc hrsp (n := n)
      (by rw [hrdi]; exact hn) hn0 hok hcov fun σ σ' st2 hr8 hruns hx hR' hkb hla hkl hnew => ?_).mono
        fun _ h => .inl h
    rw [hσ]
    exact ⟨hX lf hch hc σ σ' st2 hx hR' hkb hla hkl hnew,
      by rw [gC_nil, ite_eq_left_of_eq_true _ _ (eq_true rfl)], CallRec.of_run hstp hcall.1 hcall.2 hruns hr8⟩

/-- **A walk of stops and one call of `malloc`** of `n > 0` bytes, returning at `B`, its leaves `leafA`'s. -/
theorem mallocStep (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S) (hmal : MallocSpec rt Sr) {A B : Cut2}
    {tgt : Nat → Option Cut2} {res : Nat} {o i o' i' : Bool} (hAr : A.rs = rsS2 o i) (hAd : A.dirty = dirtyS2 o i)
    (hAl : A.labels = labs1) (hAa : A.aliases = aliasD) (hBr : B.rs = rsS2 o' i') (hBb : B.bounds = boundsD)
    (hBa : B.aliases = aliasD) (hBi : B.i = A.ret) (hlen : B.rs.length ≤ A.rs.length) (hres : 93 ≤ res)
    (hw : walkOkS A tgt res = true) (htgt : tgt A.ret = some B)
    {nul : Option Nat} {rf : List (SBool × Bool) → Bool}
    {chk : List (Nat × Sym) → List (SBool × Bool) → SState → Bool} {rdi : Sym}
    (hf : walkA A (leafP nul rf (.call "malloc" A.ret) B [res] chk) = true)
    (hchk : ∀ σ cs S, chk σ cs S = true → σ = [] ∧ mallocA rdi S = true)
    {X X' : (Nat → BitVec 64) → RtState → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP cold rt S σs T pool wp cell sc a k tb m0 A X g st)
    (hrf : ∀ cs, rf cs = true → CondsOk (A.envAt k g st.data) cs → StopFacts a → False)
    (hb : ∀ σ, X g σ st.data → VecBlks σs m0 o i g σ st.data)
    {n : Nat} (hn : (rdi.eval (A.envAt k g st.data)).toNat = n) (hn0 : 0 < n)
    (hX : ∀ (lf : Leaf), chk (σOfX [res] B lf.S) lf.conds lf.S = true →
      CondsOk (A.envAt k g st.data) lf.conds → ∀ σ σ' (st2 : MachineState), X g σ st.data → PastAt cold rt S σs T pool
          wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ' st2.data →
      KeepsB σs m0 σ σ' st.data st2.data →
      LiveApart σ' st2.data.dmem → (∀ y ∈ σ.live, y ∈ σ'.live) →
      (reg st2.data .rax = 0 ∨
        (Blk σs m0 (gbOf g) (reg st2.data .rax, n) σ' st2.data ∧ (reg st2.data .rax, n) ∉ σ.live)) →
      X' (gC [] [(.rax, res)] [] (A.envAt k g st.data) st2.data) σ' st2.data)
    (hi : A.i ∉ (fenceS2).B := by first | decide +kernel | exact of_decide_eq_true rfl) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtP cold rt S σs T pool wp cell sc a k tb m0 B X' g st2) ∨ Stp st2) st :=
  (mallocStepC hp h hSr hmal hAr hAd hAl hAa hBr hBb hBa hBi hlen hres hw htgt hf hchk hA hrf hb hn hn0 hX hi).mono
    fun s h => h.elim (fun ⟨g, hA⟩ => .inl ⟨g, { hA with p := hA.p.imp fun _ h => h.1 }⟩)
      fun h => .inr (h.elim id fun h => StopOk.fail (a := a) s h.1)

end

/-! ## A new `Vec` buffer -/

/-- The dispatch's regions: ghosts below `93`, sizes positive. -/
theorem rsD_ok : ∀ q ∈ rsD, q.1 < 93 ∧ 0 < q.2 := by decide

theorem rsS2_lt (o i : Bool) {r : Nat} (hr : r < rD) : (rsS2 o i)[r]? = rsD[r]? := by
  have : rsD.length = rD := rfl
  unfold rsS2
  rw [List.append_assoc, List.getElem?_append_left (by omega)]

section
variable [Host] {k : Nat} {rt₀ rt : Runtime} {S : Nat} {σs : RtState} {T : Nat} {cold : Option Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} {rel : Option
      (BitVec 64 → Prop)}
  {Stp : MachineState → Prop} [StopOk Stp a]

/-- **A cut's new `Vec` buffer** (its last region `p`, past the dispatch's) is `Fresh2`: a block handed out along
the fragment, apart from the dispatch's regions and from the live blocks the others are. -/
theorem fresh2S2 (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hA : At2 k m0 8 Out H A P g st rel) {o i : Bool} (hAr : A.rs = rsS2 o i) (hAl : A.labels = labs1)
    (hg : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧
      g 56 = tb + addrOf inTaskDtpoffLabel)
    (h87 : g 87 = addrOf ".LCPI325_0") {B : Cut2} {g' : Nat → BitVec 64}
    (he : ∀ j < 93, g' j = g j) {o' i' : Bool} (hBr : B.rs = rsS2 o' i') {p : Nat} (hlen : B.rs.length = p + 1)
    (hborn : p ∈ B.born) {x : BitVec 64 × Nat} (hb : (B.regions g')[p]? = some x) {σ : RtState} {d : MachineData}
    {gb : BitVec 64 × Nat} (hf : Blk σs m0 gb x σ d) (hla : LiveApart σ d.dmem)
    (hmid : ∀ r2 b2 n2, rD ≤ r2 → r2 ≠ p → (B.regions g')[r2]? = some (b2, n2) → (b2, n2) ∈ σ.live ∧ (b2, n2) ≠ x) :
    Fresh2 m0 d (OutA (tb + addrOf inTaskDtpoffLabel) m0) B g' p := by
  refine fresh2_freshB (outA_ok h hS8) hlen hborn hb hf.1 hla fun r2 b2 n2 hne hb2 => ?_
  by_cases hr : r2 < rD
  · rw [Cut.regions_get, hBr, rsS2_lt _ _ hr] at hb2
    cases hq : rsD[r2]? with
    | none => rw [hq] at hb2; cases hb2
    | some q =>
      rw [hq, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨hb2a, rfl⟩ := hb2
      obtain ⟨hq1, hq2⟩ := rsD_ok q (List.mem_of_getElem? hq)
      have hrb : (A.envAt k g st.data).regions[r2]? = some (b2, q.2) := by
        show (A.regions g)[r2]? = _
        rw [Cut.regions_get, hAr, rsS2_lt _ _ hr, hq, Option.map_some, ← hb2a, he _ hq1]
      exact .inl ⟨hq2, fun j hj => rsD_start h hS8 hA (rest := (rsS2 o i).drop rD)
        (by rw [hAr]; exact rsS2_eq _ _) hAl hg h87 hr hrb hj⟩
  · exact .inr (hmid r2 b2 n2 (by omega) hne hb2)

end

/-! ## The steps -/

section
variable [Kraken.Labels] {env : Env}

/-- `σOfX`'s ghosts kept: `gOf` is the source's. -/
theorem gOf_eq_of_id {σ : List (Nat × Sym)} (h : σId σ = true) : gOf σ env = env.vars :=
  funext (gOf_id h)

end

section
variable [Host] {k : Nat} {rt₀ rt : Runtime} {S Sr : Nat} {σs : RtState} {T : Nat} {cold : Option Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {Stp : MachineState → Prop} [StopOk Stp a]

omit [StopOk Stp a] in
/-- A step that may come to a failed allocation: with `StopOk`, a stop. -/
theorem failOld (a : BuildArgs) [StopOk Stp a] {Q : MachineState → Prop} {N : Prop} {st : MachineState}
    (h : Eventually (step1 Host.exe) (fun s => Q s ∨ Stp s ∨ (FailStop s ∧ N)) st) :
    Eventually (step1 Host.exe) (fun s => Q s ∨ Stp s) st :=
  h.mono fun s h => h.imp_right fun h => h.elim id fun h => StopOk.fail (a := a) s h.1

omit [StopOk Stp a] in
/-- A step with no failed allocation (`NullG none`). -/
theorem failNone {Q : MachineState → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (h : Eventually (step1 Host.exe) (fun s => Q s ∨ Stp s ∨ (FailStop s ∧ NullG none g)) st) :
    Eventually (step1 Host.exe) (fun s => Q s ∨ Stp s) st :=
  h.mono fun _ h => h.imp_right fun h => h.elim id fun h => False.elim h.2

omit [StopOk Stp a] in
/-- A cut's facts without the call kept. -/
theorem AtP.forget {A : Cut2} {X : (Nat → BitVec 64) → RtState → MachineData → Prop} {l : Label} {ret : Int64}
    {res : Nat} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP cold rt S σs T pool wp cell sc a k tb m0 A (WithCall Stp l ret res X) g st) :
    AtP cold rt S σs T pool wp cell sc a k tb m0 A X g st :=
  { hA with p := hA.p.imp fun _ h => h.1 }

omit [StopOk Stp a] in
/-- A step to `B` with its call kept: without it. -/
theorem forgetEv {A : Cut2} {X : (Nat → BitVec 64) → RtState → MachineData → Prop} {l : Label} {ret : Int64}
    {res : Nat} {R : MachineState → Prop} {st : MachineState}
    (h : Eventually (step1 Host.exe) (fun s =>
      (∃ g, AtP cold rt S σs T pool wp cell sc a k tb m0 A (WithCall Stp l ret res X) g s) ∨ R s) st) :
    Eventually (step1 Host.exe) (fun s => (∃ g, AtP cold rt S σs T pool wp cell sc a k tb m0 A X g s) ∨ R s) st :=
  h.mono fun _ h => h.imp_left fun ⟨g, hA⟩ => ⟨g, AtP.forget hA⟩

omit [StopOk Stp a] in
/-- **From `q` allocated** (`c574`): `malloc` of the output words' `Vec` buffer's 864 bytes, to `c578`, the call kept. -/
theorem c574_stepC [PanicOk Stp a] (hp : NativeRustcX64.Sym.PlacedBut 1856 code k)
    (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S) (hmal : MallocSpec rt Sr) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtP cold rt S σs T pool wp cell sc a k tb m0 c574 (X574 σs m0) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtP cold rt S σs T pool wp cell sc a k tb m0 c578
        (WithCall Stp "malloc" (Host.addrOf (k + c578.i)) 98 (X578 σs m0)) g st2) ∨ Stp st2) st := by
  refine failNone (mallocStepC (A := c574) (B := c578) (chk := fun σ _ S => σ.isEmpty && mallocA (.lit 864) S)
      (rdi := .lit 864) hp h hSr hmal (o := false) (i := false) (o' := false) (i' := false) rfl rfl rfl
    rfl rfl rfl rfl rfl (by decide) (by decide) w574_ok rfl gx574
    (fun _ _ _ h => by simpa only [Bool.and_eq_true, List.isEmpty_iff] using h) hA (fun _ h => Bool.noConfusion h)
    (fun _ _ => ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩) (n := 864) rfl (by decide) ?_)
  intro lf _ _ σ σ' st2 ⟨hq, hb⟩ hR' hkb hla hkl hnew
  have he : ∀ j < 96, gC [] [(.rax, 98)] [] (c574.envAt k g st.data) st2.data j = g j := fun j hj => by
    rw [gC_nil, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    rfl
  have e98 : gC [] [(.rax, 98)] [] (c574.envAt k g st.data) st2.data 98 = reg st2.data .rax := by
    rw [gC_nil, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  refine ⟨hq.congr he, ?_, ?_, hla⟩
  · rw [qB_congr he, gbOf_lt he (by omega)]
    exact hb.keep hkb hkl
  · rw [qB_congr he, e98, gbOf_lt he (by omega)]
    exact NewB.of_malloc hb hnew

/-- **From `q` allocated** (`c574`): `malloc` of the output words' `Vec` buffer's 864 bytes, to `c578`. -/
theorem c574_step (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S) (hmal : MallocSpec rt Sr) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtP cold rt S σs T pool wp cell sc a k tb m0 c574 (X574 σs m0) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtP cold rt S σs T pool wp cell sc a k tb m0 c578 (X578 σs m0) g st2) ∨ Stp st2) st :=
  forgetEv (c574_stepC hp h hSr hmal hA)

omit [StopOk Stp a] in
/-- **The output words' `Vec` buffer's null check** (`c578`): a stop, a failed allocation (ghost 98 null), or
`c580`. -/
theorem c578_stepF [PanicOk Stp a] (hp : NativeRustcX64.Sym.PlacedBut 1856 code k)
    (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP cold rt S σs T pool wp cell sc a k tb m0 c578 (X578 σs m0) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtP cold rt S σs T pool wp cell sc a k tb m0 c580 (X580 σs m0) g st2) ∨ Stp st2 ∨
        (FailStop st2 ∧ NullG (some 98) g)) st := by
  obtain ⟨⟨hB, -, -, h87⟩, -⟩ := id hA.p
  refine edgeStepC (A := c578) (B := c580) hp h hS8 (o := false) (i := false) (o' := true)
      (i' := false) rfl rfl rfl rfl rfl rfl
    w578_ok rfl gx578 rfl hA (fun _ h => Bool.noConfusion h)
        (fun _ _ => ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩) ?_ ?_
  · intro lf st1 σ hchk hc hr1 ⟨hq, hbs, hn, hla⟩ hkb hk
    simp only [Bool.and_eq_true] at hchk
    rw [gOf_eq_of_id hchk.1]
    have h98 := null_ne hc hchk.2
    have hn1 := hn.keep hkb (fun _ h => h)
    have hb98 : Blk σs m0 (gbOf g) (g 98, 864) σ st1.data := hn1.resolve_left h98 |>.1
    exact fresh2S2 h hS8 hA rfl rfl ⟨hB.2.1, hB.2.2.1, hB.2.2.2.1⟩ h87 (fun _ _ => rfl) rfl rfl (by decide) rfl
      hb98 (LiveApart.keep hla hk) fun r2 _ _ h1 h2 hb2 => by
        rw [Cut.regions_get, List.getElem?_eq_none (by
          show (rsS2 true false).length ≤ r2
          have : (rsS2 true false).length = rD + 1 := rfl
          have : pOf c578 c580 = rD := rfl
          omega)] at hb2
        cases hb2
  · intro lf st1 σ hchk hc hr1 ⟨hq, hbs, hn, hla⟩ hkb hk
    simp only [Bool.and_eq_true] at hchk
    rw [gOf_eq_of_id hchk.1]
    exact ⟨hq, (hn.keep hkb (fun _ h => h)).add (hbs.keep hkb (fun _ h => h)) (null_ne hc hchk.2)
      (LiveApart.keep hla hk)⟩

/-- **The output words' `Vec` buffer's null check** (`c578`): a stop, or `c580`. -/
theorem c578_step (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP cold rt S σs T pool wp cell sc a k tb m0 c578 (X578 σs m0) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtP cold rt S σs T pool wp cell sc a k tb m0 c580 (X580 σs m0) g st2) ∨ Stp st2) st :=
  failOld a (c578_stepF hp h hS8 hA)

omit [StopOk Stp a] in
/-- **The output words' `Vec` buffer not null** (`c580`): `steps` read and checked (`steps < 61`), to `cL 0`. -/
theorem c580_step [PanicOk Stp a] (hp : NativeRustcX64.Sym.PlacedBut 1856 code k)
    (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP cold rt S σs T pool wp cell sc a k tb m0 c580 (X580 σs m0) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtP cold rt S σs T pool wp cell sc a k tb m0 (cL 0) (XL σs m0 a 0) g st2) ∨ Stp st2) st := by
  obtain ⟨⟨hB, -⟩, -⟩ := id hA.p
  have h49 := start_taus h hB
  have hs64 : stepsLog a < 64 := h.shape.2.2.left
  refine failNone (g := g) <| edgeStepC (A := c580) (B := cL 0) hp h hS8 (o := true) (i := false) (o' := true)
      (i' := false) rfl rfl rfl rfl rfl rfl
    w580_ok rfl gx580 rfl hA (fun _ h hc hf => cond580_ge hf.heightLt h49 (allOf_mem hc (List.contains_iff_mem.mp h)))
    (fun _ hx => ⟨fun _ => hx.2.1 _ (by simp [L1]) (by simp),
      fun h => absurd h (by decide)⟩) (fun _ _ _ _ _ _ _ _ _ => fresh2_none (by decide)) ?_
  intro lf st1 σ hchk hc hr1 ⟨hq, hbs⟩ hkb hk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  rw [hchk.1]
  have hcond : cond580.eval (c580.envAt k g st.data) = true := allOf_mem hc (List.contains_iff_mem.mp hchk.2)
  have h61 := cond580_lt hs64 h49 hcond
  refine ⟨hq.congr' rfl rfl rfl rfl, ⟨?_, ?_, ?_, h61, rfl⟩, ?_⟩
  · exact s49_eval hs64 h49
  · show BinOp.apply .shl .W64 (BitVec.ofNat 64 1) (s49.eval (c580.envAt k g st.data)) = _
    rw [s49_eval hs64 h49, shl1 _ hs64]
    rfl
  · show BinOp.apply .shl .W64 (BitVec.ofNat 64 8) (s49.eval (c580.envAt k g st.data)) = _
    rw [s49_eval hs64 h49, shl8 _ h61]
    rfl
  · rw [LO_congr (k := 0) rfl rfl rfl fun _ h => absurd h (Nat.not_lt_zero _)]
    exact (hbs.keep hkb (fun _ h => h) : Blks σs m0 (gbOf g) (L1 g ++ []) σ st1.data)

omit [Host] in
/-- A block's `8 · 2^steps` bytes fit in a word. -/
theorem blk_lt {s : Nat} (hs : s < 61) : 8 * 2 ^ s < 2 ^ 64 := by
  have := Nat.pow_lt_pow_right (show 1 < 2 by decide) hs
  calc 8 * 2 ^ s < 8 * 2 ^ 61 := Nat.mul_lt_mul_of_pos_left this (by decide)
    _ = 2 ^ 64 := by rw [show 64 = 3 + 61 from rfl, Nat.pow_add]

omit [Host] in
/-- `steps`' ghost 97, as `malloc`'s size. -/
theorem g97_toNat [Kraken.Labels] {g : Nat → BitVec 64} (hs : StepsG a g) : (g 97).toNat = 8 * stepsOf a := by
  rw [hs.2.2.1, BitVec.toNat_ofNat, stepsOf_eq]
  exact Nat.mod_eq_of_lt (blk_lt hs.2.2.2.1)

omit [Host] in
theorem stepsOf_pos : 0 < 8 * stepsOf a := Nat.mul_pos (by decide) (Nat.two_pow_pos _)

omit [Host] in
/-- A call's ghosts with none from its leaf: but the result's, the source's. -/
theorem gC_ne [Kraken.Labels] {env : Env} {res : Nat} {d2 : MachineData} {j : Nat} (hj : j ≠ res) :
    gC [] [(.rax, res)] [] env d2 j = env.vars j := by
  rw [gC_nil, ite_eq_right_of_eq_false _ _ (eq_false hj)]

omit [Host] in
theorem gC_res [Kraken.Labels] {env : Env} {res : Nat} {d2 : MachineData} :
    gC [] [(.rax, res)] [] env d2 res = reg d2 .rax := by
  rw [gC_nil, ite_eq_left_of_eq_true _ _ (eq_true rfl)]

omit [StopOk Stp a] in
/-- **The output loop's head** (`cL k`): `malloc` of block `k`, to `cR k`, the call kept. -/
theorem cL_stepC [PanicOk Stp a] (hp : NativeRustcX64.Sym.PlacedBut 1856 code k)
    (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S) (hmal : MallocSpec rt Sr) {j : Nat} (hj : j < 36)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP cold rt S σs T pool wp cell sc a k tb m0 (cL j) (XL σs m0 a j) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtP cold rt S σs T pool wp cell sc a k tb m0 (cR j)
        (WithCall Stp "malloc" (Host.addrOf (k + (cR j).i)) (101 + j) (XR σs m0 a j)) g st2) ∨ Stp st2) st := by
  obtain ⟨-, -, σ0, -, -, hx0⟩ := id hA.p
  refine failNone (g := g) <| mallocStepC (hi := show (607 : Nat) ∉ fenceS2.B by decide +kernel) (A := cL j) (B := cR j)
      (chk := fun σ _ S => σ.isEmpty && mallocA (.var 97) S)
      (rdi := .var 97) hp h hSr hmal (o := true) (i := false) (o' := true) (i' := false) rfl rfl rfl
    rfl rfl rfl rfl rfl (Nat.le_refl _) (by omega) (wL_ok ⟨j, hj⟩) rfl (gxL j hj)
    (fun _ _ _ h => by simpa only [Bool.and_eq_true, List.isEmpty_iff] using h) hA (fun _ h => Bool.noConfusion h)
    (fun _ hx => ⟨fun _ => hx.2.2.1 _ (by simp [LO, L1]) (by simp), fun h => absurd h (by decide)⟩)
    (n := 8 * stepsOf a) (g97_toNat hx0.2.1) stepsOf_pos ?_
  intro lf _ _ σ σ' st2 ⟨hq, hst, hbs⟩ hR' hkb hla hkl hnew
  have he : ∀ i < 101 + j, gC [] [(.rax, 101 + j)] [] (cL j |>.envAt k g st.data) st2.data i = g i :=
    fun i hi => gC_ne (by omega)
  refine ⟨⟨hq.congr fun i hi => he i (by omega), hst.congr fun i hi => he i (by omega), ?_⟩, ?_, hla⟩
  · rw [LO_congr_lt he, gbOf_lt he (by omega)]
    exact hbs.keep hkb hkl
  · rw [LO_congr_lt he, gC_res, gbOf_lt he (by omega)]
    exact NewB.of_malloc hbs hnew

/-- **The output loop's head** (`cL k`): `malloc` of block `k`, to `cR k`. -/
theorem cL_step (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S) (hmal : MallocSpec rt Sr) {j : Nat} (hj : j < 36)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP cold rt S σs T pool wp cell sc a k tb m0 (cL j) (XL σs m0 a j) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtP cold rt S σs T pool wp cell sc a k tb m0 (cR j) (XR σs m0 a j) g st2) ∨ Stp st2) st :=
  forgetEv (cL_stepC hp h hSr hmal hj hA)

omit [StopOk Stp a] in
/-- **After block `k`'s `malloc`** (`cR k`, `k < 35`): a failed allocation (ghost `101 + k` null), or block `k` not
null, to `cL (k + 1)`. -/
theorem cR_stepF [PanicOk Stp a] (hp : NativeRustcX64.Sym.PlacedBut 1856 code k)
    (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    {j : Nat} (hj : j < 35)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP cold rt S σs T pool wp cell sc a k tb m0 (cR j) (XR σs m0 a j) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtP cold rt S σs T pool wp cell sc a k tb m0 (cL (j + 1)) (XL σs m0 a (j + 1)) g st2) ∨ Stp st2 ∨
        (FailStop st2 ∧ NullG (some (101 + j)) g)) st := by
  refine edgeStepC (hi := show (610 : Nat) ∉ fenceS2.B by decide +kernel) (A := cR j) (B := cL (j + 1)) (rf := noPanic)
    (chk := fun σ c _ => σId σ && c.contains (nullC (101 + j), false)) hp h hS8 (o := true) (i := false) (o' := true)
      (i' := false) rfl rfl rfl rfl
    rfl rfl (wR_ok ⟨j, by omega⟩) rfl (gxR j hj) rfl hA (fun _ h => Bool.noConfusion h)
    (fun _ hx => ⟨fun _ => hx.1.2.2.1 _ (by simp [LO, L1]) (by simp), fun h => absurd h (by decide)⟩)
    (fun _ _ _ _ _ _ _ _ _ => fresh2_none
        (by unfold pOf; exact Nat.le_of_eq (Nat.min_self (rsS2 true false).length).symm)) ?_
  intro lf st1 σ hchk hc hr1 ⟨⟨hq, hst, hbs⟩, hn, hla⟩ hkb hk
  simp only [Bool.and_eq_true] at hchk
  rw [gOf_eq_of_id hchk.1]
  show XL σs m0 a (j + 1) g σ st1.data
  refine ⟨hq, hst, ?_⟩
  unfold LO
  rw [outs_succ, ← List.append_assoc]
  exact (hn.keep hkb (fun _ h => h)).add (hbs.keep hkb (fun _ h => h)) (null_ne hc hchk.2)
    (LiveApart.keep hla hk)

/-- **After block `k`'s `malloc`** (`cR k`, `k < 35`): block `k` not null, to `cL (k + 1)`. -/
theorem cR_step (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    {j : Nat} (hj : j < 35)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP cold rt S σs T pool wp cell sc a k tb m0 (cR j) (XR σs m0 a j) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtP cold rt S σs T pool wp cell sc a k tb m0 (cL (j + 1)) (XL σs m0 a (j + 1)) g st2) ∨ Stp st2) st :=
  failOld a (cR_stepF hp h hS8 hj hA)

omit [StopOk Stp a] in
/-- **After the last output block's `malloc`** (`cR 35`): a failed allocation (ghost 136 null), or block `35` not null,
`malloc` of the input words' `648` bytes, to `c622`, the call kept. -/
theorem cR35_stepF [PanicOk Stp a] (hp : NativeRustcX64.Sym.PlacedBut 1856 code k)
    (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S) (hmal : MallocSpec rt Sr)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP cold rt S σs T pool wp cell sc a k tb m0 (cR 35) (XR σs m0 a 35) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtP cold rt S σs T pool wp cell sc a k tb m0 c622
        (WithCall Stp "malloc" (Host.addrOf (k + c622.i)) 99 (X622 σs m0 a)) g st2) ∨ Stp st2 ∨
        (FailStop st2 ∧ NullG (some 136) g)) st := by
  refine mallocStepC (A := cR 35) (B := c622)
    (chk := fun σ c S => σ.isEmpty && c.contains (nullC 136, false) && mallocA (.lit 648) S)
        (rdi := .lit 648) hp h hSr hmal (o := true) (i := false) (o' := true) (i' := false) rfl rfl rfl
    rfl rfl rfl rfl rfl (Nat.le_refl _) (by omega) (wR_ok ⟨35, by omega⟩) rfl gxR_35
    (fun _ _ _ h => by
      simp only [Bool.and_eq_true, List.isEmpty_iff] at h
      exact ⟨h.1.1, h.2⟩) hA (fun _ h => Bool.noConfusion h)
    (fun _ hx => ⟨fun _ => hx.1.2.2.1 _ (by simp [LO, L1]) (by simp), fun h => absurd h (by decide)⟩)
    (n := 648) rfl (by decide) ?_
  intro lf hch hc σ σ' st2 ⟨⟨hq, hst, hbs⟩, hn, hla⟩ hR' hkb hla' hkl hnew
  simp only [Bool.and_eq_true] at hch
  have hb36 : Blks σs m0 (gbOf g) (LO a g 36) σ st.data := by
    unfold LO
    rw [outs_succ, ← List.append_assoc]
    exact hn.add hbs (null_ne hc hch.1.2) hla
  have he : ∀ i, i ≠ 99 → gC [] [(.rax, 99)] [] ((cR 35).envAt k g st.data) st2.data i = g i :=
    fun i hi => gC_ne hi
  have hLO : LO a (gC [] [(.rax, 99)] [] ((cR 35).envAt k g st.data) st2.data) 36 = LO a g 36 :=
    LO_congr (he 94 (by decide)) (he 95 (by decide)) (he 98 (by decide)) fun w _ => he _ (by omega)
  refine ⟨⟨hq.congr fun i hi => he i (by omega), hst.congr fun i hi => he i (by omega), ?_⟩, ?_, hla'⟩
  · rw [hLO, gbOf_congr (he 22 (by decide)) (he 26 (by decide))]
    exact hb36.keep hkb hkl
  · rw [hLO, gC_res, gbOf_congr (he 22 (by decide)) (he 26 (by decide))]
    exact NewB.of_malloc hb36 hnew

/-- **After the last output block's `malloc`** (`cR 35`): block `35` not null, `malloc` of the input words' `648`
bytes, to `c622`. -/
theorem cR35_step (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S) (hmal : MallocSpec rt Sr)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP cold rt S σs T pool wp cell sc a k tb m0 (cR 35) (XR σs m0 a 35) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtP cold rt S σs T pool wp cell sc a k tb m0 c622 (X622 σs m0 a) g st2) ∨ Stp st2) st :=
  forgetEv (failOld a (cR35_stepF hp h hSr hmal hA))

omit [StopOk Stp a] in
/-- **The input words' `Vec` buffer's null check** (`c622`): a stop, a failed allocation (ghost 99 null), or
`c625`. -/
theorem c622_stepF [PanicOk Stp a] (hp : NativeRustcX64.Sym.PlacedBut 1856 code k)
    (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP cold rt S σs T pool wp cell sc a k tb m0 c622 (X622 σs m0 a) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtP cold rt S σs T pool wp cell sc a k tb m0 c625 (X625 σs m0 a) g st2) ∨ Stp st2 ∨
        (FailStop st2 ∧ NullG (some 99) g)) st := by
  obtain ⟨⟨hB, -, -, h87⟩, -⟩ := id hA.p
  have m98 : ∀ {g : Nat → BitVec 64}, (g 98, 864) ∈ LO a g 36 := by simp [LO, L1]
  refine edgeStepC (A := c622) (B := c625) hp h hS8 (o := true) (i := false) (o' := true)
      (i' := true) rfl rfl rfl rfl rfl rfl
    w622_ok rfl gx622 rfl hA (fun _ h => Bool.noConfusion h)
        (fun _ hx => ⟨fun _ => hx.1.2.2.1 _ m98 (by simp), fun h => absurd h (by decide)⟩) ?_ ?_
  · intro lf st1 σ hchk hc hr1 ⟨⟨hq, hst, hbs⟩, hn, hla⟩ hkb hk
    simp only [Bool.and_eq_true] at hchk
    rw [gOf_eq_of_id hchk.1]
    have hb99 : Blk σs m0 (gbOf g) (g 99, 648) σ st1.data :=
      ((hn.keep hkb (fun _ h => h)).resolve_left (null_ne hc hchk.2)).1
    have hr98 : (c625.regions g)[rD]? = some (g 98, 864) := by rw [Cut.regions_get]; rfl
    exact fresh2S2 h hS8 hA rfl rfl ⟨hB.2.1, hB.2.2.1, hB.2.2.2.1⟩ h87 (fun _ _ => rfl) rfl rfl (by decide)
      (by rw [Cut.regions_get]; rfl) hb99 (LiveApart.keep hla hk) fun r2 b2 n2 h1 h2 hb2 => by
        have hp' : pOf c622 c625 = rD + 1 := rfl
        have hr2 : r2 = rD := by
          rcases Nat.lt_or_ge r2 (rD + 2) with h3 | h3
          · omega
          · rw [Cut.regions_get, List.getElem?_eq_none (by show (rsS2 true true).length ≤ r2; exact h3)] at hb2
            cases hb2
        subst hr2
        rw [hr98] at hb2
        cases hb2
        exact ⟨(hbs.1 _ m98 (by simp)).1.1.1, fun he => absurd (congrArg Prod.snd he) (by simp)⟩
  · intro lf st1 σ hchk hc hr1 ⟨⟨hq, hst, hbs⟩, hn, hla⟩ hkb hk
    simp only [Bool.and_eq_true] at hchk
    rw [gOf_eq_of_id hchk.1]
    exact ⟨hq, hst, (hn.keep hkb (fun _ h => h)).add (hbs.keep hkb (fun _ h => h)) (null_ne hc hchk.2)
      (LiveApart.keep hla hk)⟩

/-- **The input words' `Vec` buffer's null check** (`c622`): a stop, or `c625`. -/
theorem c622_step (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP cold rt S σs T pool wp cell sc a k tb m0 c622 (X622 σs m0 a) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtP cold rt S σs T pool wp cell sc a k tb m0 c625 (X625 σs m0 a) g st2) ∨ Stp st2) st :=
  failOld a (c622_stepF hp h hS8 hA)

omit [StopOk Stp a] in
/-- **The input words' `Vec` buffer not null** (`c625`): `malloc` of input block `0`, to `cU 0`, the call kept. -/
theorem c625_stepC [PanicOk Stp a] (hp : NativeRustcX64.Sym.PlacedBut 1856 code k)
    (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S) (hmal : MallocSpec rt Sr)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP cold rt S σs T pool wp cell sc a k tb m0 c625 (X625 σs m0 a) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtP cold rt S σs T pool wp cell sc a k tb m0 (cU 0)
        (WithCall Stp "malloc" (Host.addrOf (k + (cU 0).i)) 137 (XU σs m0 a 0)) g st2) ∨ Stp st2) st := by
  obtain ⟨-, -, σ0, -, -, hx0⟩ := id hA.p
  refine failNone (g := g) <| mallocStepC (A := c625) (B := cU 0)
      (chk := fun σ _ S => σ.isEmpty && mallocA (.var 97) S)
      (rdi := .var 97) hp h hSr hmal (o := true) (i := true) (o' := true) (i' := true) rfl rfl rfl
    rfl rfl rfl rfl rfl (Nat.le_refl _) (by omega) w625_ok rfl gx625
    (fun _ _ _ h => by simpa only [Bool.and_eq_true, List.isEmpty_iff] using h) hA
    (fun _ h hc hf => cond625_ge hf.heightLt hx0.2.1.1 (allOf_mem hc (List.contains_iff_mem.mp h)))
    (fun _ hx => ⟨fun _ => hx.2.2.1 _ (by simp [LU, LO, L1]) (by simp),
      fun _ => hx.2.2.1 _ (by simp [LU]) (by simp)⟩)
    (n := 8 * stepsOf a) (g97_toNat hx0.2.1) stepsOf_pos ?_
  intro lf _ _ σ σ' st2 ⟨hq, hst, hbs⟩ hR' hkb hla hkl hnew
  have he : ∀ i < 137 + 0, gC [] [(.rax, 137)] [] (c625.envAt k g st.data) st2.data i = g i :=
    fun i hi => gC_ne (by omega)
  refine ⟨hq.congr fun i hi => he i (by omega), hst.congr fun i hi => he i (by omega), ?_, ?_, hla⟩
  · rw [LU_congr_lt he, gbOf_lt he (by omega)]
    exact hbs.keep hkb hkl
  · rw [LU_congr_lt he, gbOf_lt he (by omega)]
    exact NewB.of_malloc hbs hnew

/-- **The input words' `Vec` buffer not null** (`c625`): `malloc` of input block `0`, to `cU 0`. -/
theorem c625_step (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S) (hmal : MallocSpec rt Sr)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP cold rt S σs T pool wp cell sc a k tb m0 c625 (X625 σs m0 a) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtP cold rt S σs T pool wp cell sc a k tb m0 (cU 0) (XU σs m0 a 0) g st2) ∨ Stp st2) st :=
  forgetEv (c625_stepC hp h hSr hmal hA)

omit [Host] in
/-- The unrolled `malloc`s' returns are not the allocations' end. -/
theorem retsU_ne : ∀ j < 26, retsU.getD (j + 1) 0 ≠ 829 := by decide

omit [StopOk Stp a] in
/-- **After input block `j`'s `malloc`** (`cU j`, `j < 26`): a failed allocation (ghost `137 + j` null), or block `j`
not null, `malloc` of block `j + 1`, to `cU (j + 1)`, the call kept. -/
theorem cU_stepF [PanicOk Stp a] (hp : NativeRustcX64.Sym.PlacedBut 1856 code k)
    (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S) (hmal : MallocSpec rt Sr) {j : Nat} (hj : j < 26)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP cold rt S σs T pool wp cell sc a k tb m0 (cU j) (XU σs m0 a j) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtP cold rt S σs T pool wp cell sc a k tb m0 (cU (j + 1))
        (WithCall Stp "malloc" (Host.addrOf (k + (cU (j + 1)).i)) (138 + j) (XU σs m0 a (j + 1))) g st2) ∨ Stp st2 ∨
        (FailStop st2 ∧ NullG (some (137 + j)) g)) st := by
  obtain ⟨-, -, σ0, -, -, hx0⟩ := id hA.p
  refine mallocStepC (hi := (by decide +kernel : ∀ k : Fin 27, (cU k).i ∉ fenceS2.B) ⟨j, by omega⟩) (A := cU j) (B := cU (j + 1))
    (chk := fun σ c S => σ.isEmpty && c.contains (nullC (137 + j),
        false) && mallocA (.var 97) S) (rdi := .var 97) hp h hSr hmal (o := true) (i := true) (o' := true)
        (i' := true) rfl rfl
    rfl rfl rfl rfl rfl rfl (Nat.le_refl _) (by omega) (wU_ok ⟨j, by omega⟩)
    (by
      show (if retsU.getD (j + 1) 0 = 829 then some c829
        else if retsU.getD (j + 1) 0 = retsU.getD (j + 1) 0 then some (cU (j + 1)) else none) = _
      rw [ite_eq_right_of_eq_false _ _ (eq_false (retsU_ne j hj)), ite_eq_left_of_eq_true _ _ (eq_true rfl)]) (gxU j hj)
    (fun _ _ _ h => by
      simp only [Bool.and_eq_true, List.isEmpty_iff] at h
      exact ⟨h.1.1, h.2⟩) hA (fun _ h => Bool.noConfusion h)
    (fun _ hx => ⟨fun _ => hx.2.2.1.1 _ (by simp [LU, LO, L1]) (by simp),
      fun _ => hx.2.2.1.1 _ (by simp [LU]) (by simp)⟩)
    (n := 8 * stepsOf a) (g97_toNat hx0.2.1) stepsOf_pos ?_
  intro lf hch hc σ σ' st2 ⟨hq, hst, hbs, hn, hla⟩ hR' hkb hla' hkl hnew
  simp only [Bool.and_eq_true] at hch
  have hb : Blks σs m0 (gbOf g) (LU a g (j + 1)) σ st.data := by
    unfold LU
    rw [ins_succ, ← List.append_assoc]
    exact hn.add hbs (null_ne hc hch.1.2) hla
  have he : ∀ i < 137 + (j + 1), gC [] [(.rax, 138 + j)] [] ((cU j).envAt k g st.data) st2.data i = g i :=
    fun i hi => gC_ne (by omega)
  refine ⟨hq.congr fun i hi => he i (by omega), hst.congr fun i hi => he i (by omega), ?_, ?_, hla'⟩
  · rw [LU_congr_lt he, gbOf_lt he (by omega)]
    exact hb.keep hkb hkl
  · rw [LU_congr_lt he, show 137 + (j + 1) = 138 + j by omega, gC_res, gbOf_lt he (by omega)]
    exact NewB.of_malloc hb hnew

/-- **After input block `j`'s `malloc`** (`cU j`, `j < 26`): block `j` not null, `malloc` of block `j + 1`, to
`cU (j + 1)`. -/
theorem cU_step (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S) (hmal : MallocSpec rt Sr) {j : Nat} (hj : j < 26)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP cold rt S σs T pool wp cell sc a k tb m0 (cU j) (XU σs m0 a j) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtP cold rt S σs T pool wp cell sc a k tb m0 (cU (j + 1)) (XU σs m0 a (j + 1)) g st2) ∨ Stp st2) st :=
  forgetEv (failOld a (cU_stepF hp h hSr hmal hj hA))

omit [StopOk Stp a] in
/-- **After the last input block's `malloc`** (`cU 26`): a failed allocation (ghost 163 null), or block `26` not null,
to the allocations' end `c829`. -/
theorem cU26_stepF [PanicOk Stp a] (hp : NativeRustcX64.Sym.PlacedBut 1856 code k)
    (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP cold rt S σs T pool wp cell sc a k tb m0 (cU 26) (XU σs m0 a 26) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtP cold rt S σs T pool wp cell sc a k tb m0 c829 (X829 σs m0 a) g st2) ∨ Stp st2 ∨
        (FailStop st2 ∧ NullG (some 163) g)) st := by
  refine edgeStepC (A := cU 26) (B := c829) (rf := noPanic)
    (chk := fun σ c _ => σId σ && c.contains (nullC 163, false)) hp h hS8 (o := true) (i := true) (o' := true)
      (i' := true) rfl rfl rfl rfl rfl rfl
    (wU_ok ⟨26, by omega⟩) rfl gxU_26 rfl hA (fun _ h => Bool.noConfusion h)
    (fun _ hx => ⟨fun _ => hx.2.2.1.1 _ (by simp [LU, LO, L1]) (by simp),
      fun _ => hx.2.2.1.1 _ (by simp [LU]) (by simp)⟩)
    (fun _ _ _ _ _ _ _ _ _ => fresh2_none
        (by unfold pOf; exact Nat.le_of_eq (Nat.min_self (rsS2 true true).length).symm)) ?_
  intro lf st1 σ hchk hc hr1 ⟨hq, hst, hbs, hn, hla⟩ hkb hk
  simp only [Bool.and_eq_true] at hchk
  rw [gOf_eq_of_id hchk.1]
  show X829 σs m0 a g σ st1.data
  refine ⟨hq, hst, ?_⟩
  unfold LU
  rw [ins_succ, ← List.append_assoc]
  exact (hn.keep hkb (fun _ h => h)).add (hbs.keep hkb (fun _ h => h)) (null_ne hc hchk.2)
    (LiveApart.keep hla hk)

/-- **After the last input block's `malloc`** (`cU 26`): block `26` not null, to the allocations' end `c829`. -/
theorem cU26_step (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP cold rt S σs T pool wp cell sc a k tb m0 (cU 26) (XU σs m0 a 26) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtP cold rt S σs T pool wp cell sc a k tb m0 c829 (X829 σs m0 a) g st2) ∨ Stp st2) st :=
  failOld a (cU26_stepF hp h hS8 hA)

/-! ## The run -/

/-- A step to `Q` or a stop, then from `Q` to `Q'` or a stop. -/
theorem ev_then {P Q : MachineState → Prop} {st : MachineState}
    (h : Eventually (step1 Host.exe) (fun s => P s ∨ Stp s) st)
    (k : ∀ s, P s → Eventually (step1 Host.exe) (fun s => Q s ∨ Stp s) s) :
    Eventually (step1 Host.exe) (fun s => Q s ∨ Stp s) st :=
  h.bind fun s hs => hs.elim (k s) fun h => .done _ (.inr h)

/-- **The output loop** from `cL j`: to `c622` or a stop. -/
theorem cL_run (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hSr : Sr + 8 ≤ S) (hmal : MallocSpec rt Sr) :
    ∀ n j, j + n = 35 → ∀ {g : Nat → BitVec 64} {st : MachineState},
      AtP cold rt S σs T pool wp cell sc a k tb m0 (cL j) (XL σs m0 a j) g st →
      Eventually (step1 Host.exe) (fun st2 =>
        (∃ g, AtP cold rt S σs T pool wp cell sc a k tb m0 c622 (X622 σs m0 a) g st2) ∨ Stp st2) st := by
  intro n
  induction n with
  | zero =>
    intro j hj g st hA
    obtain rfl : j = 35 := by omega
    exact ev_then (cL_step hp h hSr hmal (by omega) hA) fun _ ⟨_, hA⟩ =>
      cR35_step hp h hSr hmal hA
  | succ n ih =>
    intro j hj g st hA
    exact ev_then (cL_step hp h hSr hmal (by omega) hA) fun _ ⟨_, hA⟩ =>
      ev_then (cR_step hp h hS8 (by omega) hA) fun _ ⟨_, hA⟩ => ih (j + 1) (by omega) hA

/-- **The input blocks** from `cU j`: to `c829` or a stop. -/
theorem cU_run (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hSr : Sr + 8 ≤ S) (hmal : MallocSpec rt Sr) :
    ∀ n j, j + n = 26 → ∀ {g : Nat → BitVec 64} {st : MachineState},
      AtP cold rt S σs T pool wp cell sc a k tb m0 (cU j) (XU σs m0 a j) g st →
      Eventually (step1 Host.exe) (fun st2 =>
        (∃ g, AtP cold rt S σs T pool wp cell sc a k tb m0 c829 (X829 σs m0 a) g st2) ∨ Stp st2) st := by
  intro n
  induction n with
  | zero =>
    intro j hj g st hA
    obtain rfl : j = 26 := by omega
    exact cU26_step hp h hS8 hA
  | succ n ih =>
    intro j hj g st hA
    exact ev_then (cU_step hp h hSr hmal (by omega) hA) fun _ ⟨_, hA⟩ => ih (j + 1) (by omega) hA

/-- **The allocations** from `q` allocated (`c574`) to their end `c829`, or a stop. -/
theorem c574_run (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    (hSr : Sr + 8 ≤ S) (hmal : MallocSpec rt Sr) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP cold rt S σs T pool wp cell sc a k tb m0 c574 (X574 σs m0) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtP cold rt S σs T pool wp cell sc a k tb m0 c829 (X829 σs m0 a) g st2) ∨ Stp st2) st :=
  ev_then (c574_step hp h hSr hmal hA) fun _ ⟨_, hA⟩ =>
    ev_then (c578_step hp h hS8 hA) fun _ ⟨_, hA⟩ =>
    ev_then (c580_step hp h hS8 hA) fun _ ⟨_, hA⟩ =>
    ev_then (cL_run hp h hS8 hSr hmal 35 0 rfl hA) fun _ ⟨_, hA⟩ =>
    ev_then (c622_step hp h hS8 hA) fun _ ⟨_, hA⟩ =>
    ev_then (c625_step hp h hSr hmal hA) fun _ ⟨_, hA⟩ =>
    cU_run hp h hS8 hSr hmal 26 0 rfl hA

end

/-! ## The allocations with their failed `malloc`s named -/

section
variable [Host] {k : Nat} {rt₀ rt : Runtime} {S Sr : Nat} {σs : RtState} {T : Nat} {cold : Option Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {Stp : MachineState → Prop} {G : Stage}

/-- **The build's `malloc`s are calls of the stage `G`** (`buildMallocs`), `prove_execution` at `k`. -/
def MallocsIn (G : Stage) (k : Nat) : Prop :=
  ∀ d ∈ buildMallocs, LibSite.c "malloc" (Host.addrOf (k + (d + 1))) VecExit ∈ G.libs

omit [Host] in
/-- The unrolled `malloc`s of the input blocks are the build's. -/
theorem cU_mallocs : ∀ j < 27, (cU j).i - 1 ∈ buildMallocs ∧ (cU j).i = (cU j).i - 1 + 1 := by decide

/-- **A step from the return of a `malloc` of the build** (`d`, kept at the cut `A`): a failed allocation with its block
null (`N`, the null check of the result's ghost `res`) is a stop of `Stp`, with the call named. -/
theorem named_at [StopOkC G Stp a] (hG : MallocsIn G k) {d : Nat} (hd : d ∈ buildMallocs) {A : Cut2}
    (hi : A.i = d + 1) {X : (Nat → BitVec 64) → RtState → MachineData → Prop} {res : Nat} {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : AtP cold rt S σs T pool wp cell sc a k tb m0 A (WithCall Stp "malloc" (Host.addrOf (k + A.i)) res X) g st)
    {Q : MachineState → Prop} {N : Prop} (hN : N → g res = 0)
    (h : AtP cold rt S σs T pool wp cell sc a k tb m0 A X g st →
      Eventually (step1 Host.exe) (fun s => Q s ∨ Stp s ∨ (FailStop s ∧ N)) st) :
    Eventually (step1 Host.exe) (fun s => Q s ∨ Stp s) st := by
  obtain ⟨-, -, σ, -, -, -, hres, hc⟩ := id hA.p
  have hG' : LibSite.c "malloc" (Host.addrOf (k + A.i)) VecExit ∈ G.libs := by
    rw [hi]
    exact hG d hd
  exact StopOkC.named (a := a) hG' hA.pc hc ((h (AtP.forget hA)).mono fun _ h =>
    h.imp_right (Or.imp_right fun ⟨hf, hn⟩ => ⟨hf, by rw [← hres]; exact hN hn⟩))

/-- **The output loop** from `cL j` to `c622` (the call kept), or a stop of `Stp`, a failed `malloc` named. -/
theorem cL_runN [StopOkC G Stp a] (hG : MallocsIn G k) (hp : NativeRustcX64.Sym.PlacedBut 1856 code k)
    (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hSr : Sr + 8 ≤ S) (hmal : MallocSpec rt Sr) :
    ∀ n j, j + n = 35 → ∀ {g : Nat → BitVec 64} {st : MachineState},
      AtP cold rt S σs T pool wp cell sc a k tb m0 (cL j) (XL σs m0 a j) g st →
      Eventually (step1 Host.exe) (fun st2 =>
        (∃ g, AtP cold rt S σs T pool wp cell sc a k tb m0 c622
          (WithCall Stp "malloc" (Host.addrOf (k + c622.i)) 99 (X622 σs m0 a)) g st2) ∨ Stp st2) st := by
  intro n
  induction n with
  | zero =>
    intro j hj g st hA
    obtain rfl : j = 35 := by omega
    exact ev_then (cL_stepC hp h hSr hmal (by omega) hA) fun _ ⟨_, hA⟩ =>
      named_at hG (d := 609) (by decide) rfl hA id (cR35_stepF hp h hSr hmal)
  | succ n ih =>
    intro j hj g st hA
    exact ev_then (cL_stepC hp h hSr hmal (by omega) hA) fun _ ⟨_, hA⟩ =>
      ev_then (named_at hG (d := 609) (by decide) rfl hA id (cR_stepF hp h hS8 (by omega))) fun _ ⟨_, hA⟩ =>
        ih (j + 1) (by omega) hA

/-- **The input blocks** from `cU j` (the call kept) to `c829`, or a stop of `Stp`, a failed `malloc` named. -/
theorem cU_runN [StopOkC G Stp a] (hG : MallocsIn G k) (hp : NativeRustcX64.Sym.PlacedBut 1856 code k)
    (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hSr : Sr + 8 ≤ S) (hmal : MallocSpec rt Sr) :
    ∀ n j, j + n = 26 → ∀ {g : Nat → BitVec 64} {st : MachineState},
      AtP cold rt S σs T pool wp cell sc a k tb m0 (cU j)
        (WithCall Stp "malloc" (Host.addrOf (k + (cU j).i)) (137 + j) (XU σs m0 a j)) g st →
      Eventually (step1 Host.exe) (fun st2 =>
        (∃ g, AtP cold rt S σs T pool wp cell sc a k tb m0 c829 (X829 σs m0 a) g st2) ∨ Stp st2) st := by
  intro n
  induction n with
  | zero =>
    intro j hj g st hA
    obtain rfl : j = 26 := by omega
    exact named_at hG (cU_mallocs 26 (by decide)).1 (cU_mallocs 26 (by decide)).2 hA id (cU26_stepF hp h hS8)
  | succ n ih =>
    intro j hj g st hA
    have e : 137 + (j + 1) = 138 + j := by omega
    exact ev_then (named_at hG (cU_mallocs j (by omega)).1 (cU_mallocs j (by omega)).2 hA id
      (cU_stepF hp h hSr hmal (by omega))) fun _ ⟨g', hA⟩ => ih (j + 1) (by omega) (g := g') (e ▸ hA)

/-- **The allocations** from `q` allocated (`c574`) to their end `c829`, or a stop of `Stp`: a failed `malloc` is
named (`StopOkC`). -/
theorem c574_runN [StopOkC G Stp a] (hG : MallocsIn G k) (hp : NativeRustcX64.Sym.PlacedBut 1856 code k)
    (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    (hSr : Sr + 8 ≤ S) (hmal : MallocSpec rt Sr) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP cold rt S σs T pool wp cell sc a k tb m0 c574 (X574 σs m0) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtP cold rt S σs T pool wp cell sc a k tb m0 c829 (X829 σs m0 a) g st2) ∨ Stp st2) st :=
  ev_then (c574_stepC hp h hSr hmal hA) fun _ ⟨_, hA⟩ =>
    ev_then (named_at hG (d := 577) (by decide) rfl hA id (c578_stepF hp h hS8)) fun _ ⟨_, hA⟩ =>
    ev_then (c580_step hp h hS8 hA) fun _ ⟨_, hA⟩ =>
    ev_then (cL_runN hG hp h hS8 hSr hmal 35 0 rfl hA) fun _ ⟨_, hA⟩ =>
    ev_then (named_at hG (d := 621) (by decide) rfl hA id (c622_stepF hp h hS8)) fun _ ⟨_, hA⟩ =>
    ev_then (c625_stepC hp h hSr hmal hA) fun _ ⟨_, hA⟩ =>
    cU_runN hG hp h hS8 hSr hmal 26 0 rfl hA

/-- **`split_stack`'s allocations** from its start (`c339`) to their end `c829`, or a stop of `Stp`: a failed
`malloc` (533 to 823, before `handle_error` at 361, 595, 635, 7599 or 7604) is named (`StopOkC`). -/
theorem s2a_named [StopOkC G Stp a] (hG : MallocsIn G k) (hp : NativeRustcX64.Sym.PlacedBut 1856 code k)
    (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hSr : Sr + 8 ≤ S) (hmal : MallocSpec rt Sr) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtP cold rt S σs T pool wp cell sc a k tb m0 c339 (fun _ _ _ => True) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtP cold rt S σs T pool wp cell sc a k tb m0 c829 (X829 σs m0 a) g st2) ∨ Stp st2) st := by
  have hS8 : 8 ≤ S := by omega
  have from574 : ∀ {g s}, AtP cold rt S σs T pool wp cell sc a k tb m0 c574 (QAt σs m0) g s →
      Eventually (step1 Host.exe) (fun st2 =>
        (∃ g, AtP cold rt S σs T pool wp cell sc a k tb m0 c829 (X829 σs m0 a) g st2) ∨ Stp st2) s :=
    fun hA => c574_runN hG hp h hS8 hSr hmal { hA with p := hA.p.imp fun _ hx => X574.of_qAt hx }
  refine (c339_stepC (Stp := Stp) hp h hSr hmal hA).bind fun s hs => ?_
  rcases hs with ⟨_, hA⟩ | ⟨_, hA⟩ | hs
  · exact ev_then (named_at hG (d := 533) (by decide) rfl hA id (c534_stepF hp h hS8)) fun _ ⟨_, hA⟩ => from574 hA
  · exact from574 hA
  · exact .done _ (.inr hs)

end

end

end ProverAsm.Layout.X64.Build

#guard_axioms ProverAsm.Layout.X64.Build.s2a_named
