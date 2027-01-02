module

public import ProverAsm.Layout.X64.Build.S2BSort
public import ProverAsm.Layout.X64.Build.S2BBcast
public import ProverAsm.Layout.X64.Build.S2BCarve

/-!
# `split_stack` (S2), its windows: the allocation

From the join `c907b` (`X907`) `split_stack` allocates the `210` windows: `.LCPI325_1`'s words at the join
(`atB_c907`), `__rust_alloc` of `3360` bytes aligned to `8` (`c907_step`, to `c916`), a null result a stop
(`handle_alloc_error`), else the windows a new block (`c916_step`, to `c919`).

- `blksPairs`, `X907.blksPL`: the allocations' blocks and the pairs' block;
- `pairs_keep`: the pairs across a step that writes none of their block's bytes;
- `atB_c907`: `.LCPI325_1`'s words at the join;
- `X916`, `X919`, `c907_step`, `c916_step`;
- `c907_stepR`: the call with a contract that says more (`E`, the reason of a `0` answer) and the call's state kept;
  `c916_stepF`: a null result a failed allocation with ghost 173 `0`, for a stop with its cause.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Model.Witness.Columns (placedOrder)
open LeanVM.Protocol.Verifier (Placement)
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- The allocations' blocks and the pairs' block (`24` bytes a pair of the capacity, ghosts 166 and 167). -/
def blksPairs (a : BuildArgs) (g : Nat → BitVec 64) : List (BitVec 64 × Nat) :=
  LU a g 27 ++ [(g 166, 24 * (g 167).toNat)]

/-- **After the windows' `__rust_alloc`** (`c916`): the join's facts, the windows (ghost 173, `3360` bytes) null or
new, not `g_powers`' buffer. -/
def X916 (σs : RtState) (m0 : MachineData) (a : BuildArgs) (g : Nat → BitVec 64)
    (σ : RtState) (d : MachineData) : Prop :=
  X907 σs m0 a g σ d ∧ NewB σs m0 (gbOf g) (g 173, 3360) (blksPairs a g) σ d ∧ LiveApart σ d.dmem ∧
    (g 173 = 0 ∨ g 26 = 0 ∨ (g 173, 3360) ≠ (g 22, 8 * (g 26).toNat))

/-- **The windows not null** (`c919` on): the join's facts, the windows a block apart from the others, not
`g_powers`' buffer. -/
def X919 (σs : RtState) (m0 : MachineData) (a : BuildArgs) (g : Nat → BitVec 64)
    (σ : RtState) (d : MachineData) : Prop :=
  X907 σs m0 a g σ d ∧ Blks σs m0 (gbOf g) (blksPairs a g ++ [(g 173, 3360)]) σ d ∧
    (g 26 = 0 ∨ (g 173, 3360) ≠ (g 22, 8 * (g 26).toNat))

omit [Kraken.Labels] in
/-- A block of no byte is apart from every block. -/
theorem blockApart_zero (x : BitVec 64 × Nat) (b : BitVec 64) : BlockApart x (b, 0) :=
  fun _ _ h => by unfold InRange at h; omega

omit [Kraken.Labels] in
/-- **The allocations' blocks and the pairs' block** at the join. -/
theorem X907.blksPL {σs : RtState} {m0 : MachineData} {a : BuildArgs}
    {g : Nat → BitVec 64} {σ : RtState} {d : MachineData} (hx : X907 σs m0 a g σ d) :
    Blks σs m0 (gbOf g) (blksPairs a g) σ d := by
  rcases hx.2.2.2.2 with ⟨h0, -⟩ | hp
  · unfold blksPairs
    rw [h0]
    refine ⟨fun y hy hp => ?_, List.pairwise_append.mpr ⟨hx.1.2.2.2, List.pairwise_singleton _ _,
      fun y _ z hz => by rw [List.mem_singleton.mp hz]; exact blockApart_zero y _⟩⟩
    rcases List.mem_append.mp hy with hy | hy
    · exact hx.1.2.2.1 y hy hp
    · rw [List.mem_singleton.mp hy] at hp
      simp at hp
  · exact hp.1

end

section
variable [Host] {k : Nat} {rt₀ rt : Runtime} {S Sr : Nat} {σs : RtState} {T : Nat} {cold : Option Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {Stp : MachineState → Prop}

omit [Host] in
/-- **The pairs across a step** whose writes `W` miss their block: the same pairs. -/
theorem pairs_keep {σ : RtState} {d d' : MachineData} {ps : List (Nat × Placement)} {g : Nat → BitVec 64}
    (hp : PairsB σs m0 a ps g σ d) (hlen : ps.length ≤ (g 167).toNat) {W : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem W) (hW : ∀ q, W q → InRange (g 166) (24 * (g 167).toNat) q → False) :
    ProverAsm.Contract.Sort.ElemsAt ProverAsm.Contract.Sort.TripleAt 24 d'.dmem (g 166) (ps.map tri) :=
  ProverAsm.Bus.X64.Sort.ElemsAt.of_eq ProverAsm.Bus.X64.Sort.tripleAt_local hp.2.1 fun i hi => by
    rw [List.length_map] at hi
    exact hs _ fun hq => hW _ hq (inR _ (by have := Nat.mul_le_mul_left 24 hlen; omega))

/-- **A byte of the pairs' block** across a call from a cut of the placements: off the walk's writes, the runtime's
memory, the callee's stack, and data memory. -/
theorem pairs_call (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hSr : Sr + 8 ≤ S)
    {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} {rel : Option
        (BitVec 64 → Prop)}
    (hA : At2 k m0 8 Out H A P g st rel) {xs : List (Nat × Nat)} (hAr : A.rs = rsB xs)
    (hAd : A.dirty = dirtyS2 true true ++ []) (hg56 : g 56 = tb + addrOf inTaskDtpoffLabel)
    {σ : RtState} (hx : X829 σs m0 a g σ st.data) {ps : List (Nat × Placement)}
    (hp : PairsB σs m0 a ps g σ st.data) (hla : LiveApart σ st1.data.dmem) (hk : Kept st.data.dmem st1.data.dmem)
    (hrsp : rspOf st1.data = Fragment.fragBase m0) {q : BitVec 64}
    (hin : InRange (g 166) (24 * (g 167).toNat) q)
    (hq : InLim (A.envAt k g st.data) (limS2 A) q ∨ σ.own q ∨ scratch st1.data Sr q ∨ (st1.data.dmem.get? q).isNone) :
    False := by
  have hvb : VecBlks σs m0 true true g σ st.data := (X829.blks (env := A.envAt k g st.data) hx).1
  obtain ⟨hbl, hpw⟩ := hp.1
  have hmem : (g 166, 24 * (g 167).toNat) ∈ LU a g 27 ++ [(g 166, 24 * (g 167).toNat)] := by simp
  have hpos : 0 < 24 * (g 167).toNat := by
    obtain ⟨j, hj, -⟩ := inRange_eq hin
    omega
  have hf := (hbl _ hmem hpos).1
  rcases hq with hq | hq | hq | hq
  · rcases limB_cases h hA hAr hAd hg56 hvb hq with hq | hq | hq | hq | hq
    · exact (fresh_byte h hS8 hf.1 hin).2.1 hq
    · exact (fresh_byte h hS8 hf.1 hin).2.2 hq
    · have h98 : (g 98, 864) ∈ LU a g 27 := by simp [LU, LO, L1]
      exact (List.pairwise_append.mp hpw).2.2 _ h98 _ (List.mem_singleton_self _) _ hq hin
    · have h99 : (g 99, 648) ∈ LU a g 27 := by simp [LU]
      exact (List.pairwise_append.mp hpw).2.2 _ h99 _ (List.mem_singleton_self _) _ hq hin
    · obtain ⟨t, ht, -⟩ := hq
      exact absurd ht List.not_mem_nil
  · obtain ⟨j, hj, rfl⟩ := inRange_eq hin
    exact hla.1 _ hf.1.1 j hj hq
  · exact (fresh_byte h hS8 hf.1 hin).1 (below_ret (Fragment.callee_scratch h.rtPre.1 hSr hrsp hq).1)
  · obtain ⟨j, hj, rfl⟩ := inRange_eq hin
    have := hk _ (hf.1.2.2.1 j hj)
    rw [Option.isNone_iff_eq_none.mp hq] at this
    cases this

omit [Host] in
/-- `.LCPI325_1`'s bytes at the start: `8` and `0`. -/
theorem lcpi1_bytes [Kraken.Labels] (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) :
    BytesAt m0.dmem (addrOf ".LCPI325_1") (LeanVM.Protocol.KeccakHash.wordBytes 8 ++ List.replicate 8 0) :=
  (h.tables _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))).1.1

/-- **`.LCPI325_1`'s words at the join**: the read-only data hold them. -/
theorem atB_c907 (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {X : (Nat → BitVec 64) → RtState → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtQ cold rt S σs T pool wp cell sc a k tb m0 c907b X g st) :
    AtQ cold rt S σs T pool wp cell sc a k tb m0 c907 X g st := by
  obtain ⟨-, hD, σ, hr, hbuf, -⟩ := id hA.p
  have hal0 : (Sym.label ".LCPI325_1").eval (c907b.envAt k g st.data) =
      (c907b.envAt k g st.data).base (rD + 2) + BitVec.ofInt 64 0 :=
    hA.m.aliases (.label ".LCPI325_1") (rD + 2) 0 (by decide +kernel)
  have hal : addrOf ".LCPI325_1" = (c907b.envAt k g st.data).base (rD + 2) := by
    rw [show addrOf ".LCPI325_1" = (Sym.label ".LCPI325_1").eval (c907b.envAt k g st.data) from rfl, hal0]
    simp
  have ht : BytesAt m0.dmem (addrOf ".LCPI325_1") (LeanVM.Protocol.KeccakHash.wordBytes 8 ++ List.replicate 8 0) :=
    lcpi1_bytes h
  have hlen : (LeanVM.Protocol.KeccakHash.wordBytes 8 ++ List.replicate 8 0).length = 16 := by decide
  have hb : ∀ i (hi : i < 16), st.data.dmem.get? (addrOf ".LCPI325_1" + BitVec.ofNat 64 i) =
      (LeanVM.Protocol.KeccakHash.wordBytes 8 ++ List.replicate 8 0)[i]? := fun i hi => by
    have hm0 := ht i (by rw [hlen]; exact hi)
    have hs : (m0.dmem.get? (addrOf ".LCPI325_1" + BitVec.ofNat 64 i)).isSome := by rw [hm0]; rfl
    rw [(quiet_rod h hS8 lcpi1_rod (inR _ hi) hs).same hr, hm0, List.getElem?_eq_getElem]
  refine At2.withWords (ws := wC1) hA fun w hw i hi => ?_
  simp only [wC1, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · simp only [Nat.zero_add] at hi ⊢
    rw [← hal, hb i (by omega)]
    interval_cases i <;> simp only [Sym.eval] <;> decide
  · simp only at hi ⊢
    rw [← hal, hb (8 + i) (by omega)]
    interval_cases i <;> simp only [Sym.eval] <;> decide

/-- **The regions past the allocations' of a cut of the windows**, each byte `.LCPI325_1`'s or one of a block handed
out along the fragment: none of the runtime's and off the callees' stack. -/
theorem extraOff_win (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) {env : Env}
    {σ : RtState}
    {d : MachineData} (hr : PastAt cold rt S σs T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ d)
    (hla : LiveApart σ d.dmem)
    (hreg : ∀ r, rD + 2 ≤ r → ∀ b n, env.regions[r]? = some (b, n) → ∀ i < n,
      InRange (addrOf ".LCPI325_1") 16 (b + BitVec.ofNat 64 i) ∨
        ∃ x, FreshB σs σ m0 x d ∧ InRange x.1 x.2 (b + BitVec.ofNat 64 i)) :
    ExtraOffB S m0 env σ := by
  intro r hr2 b n hb i hi
  have below : ∀ {q : BitVec 64}, ¬ scratchRet m0 S q → ¬ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) q :=
    fun hq hb => hq (inRange_mono hb (by omega))
  rcases hreg r hr2 b n hb i hi with hl | ⟨x, hf, hin⟩
  · obtain ⟨j, hj, he⟩ := inRange_eq hl
    obtain ⟨-, hmap, -, hby⟩ := lcpi1_ok h hS8
    rw [he]
    exact ⟨(quiet_rod h hS8 lcpi1_rod (inR _ hj) (hmap j hj)).notOwn hr, below (hby j hj).2⟩
  · obtain ⟨j, hj, he⟩ := inRange_eq hin
    refine ⟨?_, fun hb => (fresh_byte h hS8 hf.1 hin).1 (below_ret hb)⟩
    rw [he]
    exact hla.1 _ hf.1.1 j hj

end

/-! ## The join's facts across a step -/

section
variable [Kraken.Labels] {σs : RtState} {m0 : MachineData} {a : BuildArgs}

omit [Kraken.Labels] in
/-- `PairsAt` reads no ghost from 169 on. -/
theorem PairsAt.congr {ps : List (Nat × Placement)} {g g' : Nat → BitVec 64} {σ : RtState} {d : MachineData}
    (hp : PairsAt σs m0 a ps g σ d) (he : ∀ j < 169, g' j = g j) : PairsAt σs m0 a ps g' σ d := by
  unfold PairsAt PairsB at *
  rw [he 166 (by omega), he 167 (by omega), he 168 (by omega), he 22 (by omega), he 26 (by omega),
    LU_congr_lt fun i hi => he i (by omega), gbOf_lt he (by omega)]
  exact hp

omit [Kraken.Labels] in
/-- `X907` reads no ghost from 172 on. -/
theorem X907.congr {g g' : Nat → BitVec 64} {σ : RtState} {d : MachineData} (hx : X907 σs m0 a g σ d)
    (he : ∀ j < 172, g' j = g j) : X907 σs m0 a g' σ d :=
  ⟨hx.1.congr fun j hj => he j (by omega), by rw [he 171 (by omega), he 40 (by omega)]; exact hx.2.1,
    hx.2.2.congr fun j hj => he j (by omega)⟩

omit [Kraken.Labels] in
/-- **The join's facts across a step** that keeps the blocks handed out and `TABLES`' buffers, and the pairs. -/
theorem X907.keep {g : Nat → BitVec 64} {σ σ' : RtState} {d d' : MachineData} (hx : X907 σs m0 a g σ d)
    (hkb : KeepsB σs m0 σ σ' d d') (hl : ∀ y ∈ σ.live, y ∈ σ'.live)
    (he : ∀ ps, PairsB σs m0 a ps g σ d → ps.length ≤ (g 167).toNat →
      ProverAsm.Contract.Sort.ElemsAt ProverAsm.Contract.Sort.TripleAt 24 d'.dmem (g 166) (ps.map tri)) :
    X907 σs m0 a g σ' d' := by
  obtain ⟨hx829, h171, hlen, hle, hp⟩ := hx
  refine ⟨hx829.keep hkb hl, h171, hlen, hle, hp.imp id fun hp => ⟨hp.1.keep hkb hl, he _ hp hle, hp.2.2⟩⟩

end

/-! ## The windows' allocation -/

section
variable [Host] {k : Nat} {rt₀ rt : Runtime} {S Sr : Nat} {σs : RtState} {T : Nat} {cold : Option Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {Stp : MachineState → Prop}

omit [Host] in
theorem c907_rs : c907.rs = rsB rsC := rfl
omit [Host] in
theorem c907_dirty : c907.dirty = dirtyS2 true true ++ [] := rfl
omit [Host] in
theorem c907_dirtyIn : dirtyIn c907 = true := by decide +kernel
omit [Host] in
theorem c907_alookup : c907.aliases.lookup inTaskS = some (4, 0) := aliasD_lookup alC
omit [Host] in
theorem c916_rs : c916.rs = rsB rsC := rfl
omit [Host] in
theorem c916_bounds : c916.bounds = boundsD ++ [] := rfl
omit [Host] in
theorem c916_aliases : c916.aliases = aliasD ++ alC := rfl
omit [Host] in
theorem c916_dirty : c916.dirty = dirtyS2 true true ++ [] := rfl
omit [Host] in
theorem c916_dirtyIn : dirtyIn c916 = true := by decide +kernel
omit [Host] in
theorem c916_alookup : c916.aliases.lookup inTaskS = some (4, 0) := aliasD_lookup alC
omit [Host] in
theorem c919_rs : c919.rs = rsB rsWin := rfl
omit [Host] in
theorem c919_bounds : c919.bounds = boundsD ++ [] := rfl
omit [Host] in
theorem c919_aliases : c919.aliases = aliasD ++ alC := rfl

/-- `.LCPI325_1` at its label at a cut that aliases it to region `rD + 2`. -/
theorem lcpi1_base {env : Env} {S' : SState} {d : MachineData} (hm : Match env S' d)
    (hal : S'.aliases.lookup (.label ".LCPI325_1") = some (rD + 2, 0)) : env.base (rD + 2) = addrOf ".LCPI325_1" := by
  rw [show addrOf ".LCPI325_1" = (Sym.label ".LCPI325_1").eval env from rfl, hm.aliases _ _ _ hal]
  simp

/-- **The windows' `__rust_alloc`** from `c907`: `3360` bytes aligned to `8`, to `c916`, null or a new block, with a
contract whose postcondition has `E` too; the call's state `m1` kept, unless it is in `R`. -/
theorem c907_stepR (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    (hSr : Sr + 8 ≤ S) {E : MachineData → MachineData → Prop}
    (hal : ∀ σ, Spec (Kraken.label! rustAllocLabel)
      (fun m ↦ RtPre rt Sr σ m ∧ 0 < (reg m .rdi).toNat ∧ PowTwo (reg m .rsi).toNat ∧ CallRule m)
      (fun m m' ↦ ((∃ σ', Allocated rt Sr σ σ' m m' (reg m' .rax) (reg m .rdi).toNat
        (fun p ↦ p.toNat % (reg m .rsi).toNat = 0)) ∧ m'.df = false) ∧ E m m'))
    {R : MachineState → Prop}
    (hw : walkOkBG c907 tgt907 f907 = true) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtQ cold rt S σs T pool wp cell sc a k tb m0 c907 (X907 σs m0 a) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtQ cold rt S σs T pool wp cell sc a k tb m0 c916 (fun g σ d ↦ X916 σs m0 a g σ d ∧
        g 173 = reg d .rax ∧ ∃ m1 : MachineData, ¬ R ⟨m1, Kraken.label! rustAllocLabel⟩ ∧
          retOf m1 = Host.addrOf (k + 916) ∧ E m1 d) g st2) ∨ R st2) st := by
  obtain ⟨⟨hB, -⟩, -⟩ := id hA.p
  have hb : ∀ σ, X907 σs m0 a g σ st.data → BlksB σs m0 (c907.envAt k g st.data) [] g σ st.data :=
    fun σ hx => X829.blks hx.1
  have h165 : g 165 = addrOf ".LCPI325_1" := by
    rw [← lcpi1_base hA.m (by decide +kernel)]
    unfold Env.base
    rw [show (c907.envAt k g st.data).regions = c907.regions g from rfl, Cut.regions_get, c907_rs]
    rfl
  refine walkStepB hp hA hw fun lf hl hf st1 hh => ?_
  obtain ⟨hm, -, hpc⟩ := hh
  unfold f907 callI at hf
  simp only [Bool.and_eq_true, beq_iff_eq] at hf
  obtain ⟨⟨⟨⟨⟨hs, hrsp⟩, hrdi⟩, hrsi⟩, hσ⟩, hpB⟩ := hf
  rcases leafOkB_cases hl with ⟨i, hs', -⟩ | ⟨i, e, hs', -⟩ | ⟨l, e, hs', he, hle, hok, hcov⟩
  · rw [hs] at hs'
    cases hs'
  · rw [hs] at hs'
    cases hs'
  · have hl' : l = rustAllocLabel := by
      rcases hs' with hs' | hs' <;> rw [hs] at hs' <;> cases hs'
      rfl
    subst hl'
    rw [show c907.ret = 916 from rfl] at he
    have he' : e = { B := c916, call := some rustAllocLabel, res := [(.rax, 173)] } := by
      simp only [tgt907, Option.some.injEq] at he
      exact he.symm
    subst he'
    unfold σAt at hσ
    unfold pAt at hpB
    rw [hs] at hσ hpB hpc
    simp only [tgt907, Option.map_some, Option.getD_some] at hσ hpB
    set e : EdgeB := { B := c916, call := some rustAllocLabel, res := [(.rax, 173)] }
    set env := c907.envAt k g st.data
    have hg' : gOf (σB e lf.S) env = g := σIs_nil hσ env
    have hregE : ∀ {r : Reg64} {v : Sym}, regIs lf r v = true → reg st1.data r = v.eval env := fun hr' =>
      hm.regs _ _ (beq_iff_eq.mp hr')
    have hrdi' : (reg st1.data .rdi).toNat = 3360 := by rw [hregE hrdi]; rfl
    have hrsi' : (reg st1.data .rsi).toNat = 8 := by rw [hregE hrsi]; rfl
    have hlow : ∀ {d2 : MachineData} j, j ≠ 173 → gC (σB e lf.S) [(.rax, 173)] [] env d2 j = g j := fun {d2} j hj =>
      (gC_gok _ _ _ _ d2 j (by simp [exOf, hj])).trans (congrFun hg' j)
    have hpc' : st1.pc = Kraken.label! rustAllocLabel ∧ retOf st1.data = Host.addrOf (k + 916) := hpc
    obtain ⟨hpc1, hpc2⟩ := hpc'
    by_cases hR : R st1
    · exact .done _ (.inr hR)
    have hR' : ¬ R ⟨st1.data, Kraken.label! rustAllocLabel⟩ := by
      rw [← hpc1]
      exact hR
    refine (allocBR h hSr (outP_ok h hS8) (l := rustAllocLabel)
      (Pre := fun σ m => RtPre rt Sr σ m ∧ 0 < (reg m .rdi).toNat ∧ PowTwo (reg m .rsi).toNat ∧ CallRule m)
      (al := fun m p => p.toNat % (reg m .rsi).toNat = 0) hal (B := c916) (xs := rsC) (ys := rsC) (dx := [])
          (ax := alC) c907_rs c907_dirty
      rfl c907_alookup c907_dirtyIn c916_rs c916_bounds c916_aliases rfl (res := 173) (by decide) (lf := lf)
      (σB_ge (e := e) fun q hq => absurd hq List.not_mem_nil)
      (fun d2 q hq => by
        simp only [alC, List.mem_singleton] at hq
        subst hq
        show addrOf ".LCPI325_1" = ((c916.regions _)[rD + 2]?.map (·.1)).getD 0 + BitVec.ofInt 64 0
        rw [Cut.regions_get, c916_rs, show (rsB rsC)[rD + 2]? = some (165, 16) from rfl, Option.map_some,
          Option.map_some, Option.getD_some, hlow 165 (by decide), h165]
        simp)
      hA hb (fun σ hr hx => extraOff_win h hS8 hr hr.rt.1.2.1 fun r hr2 b n hb' i hi => by
        rw [show env.regions = c907.regions g from rfl, Cut.regions_get, c907_rs] at hb'
        rcases (show r = rD + 2 ∨ rD + 3 ≤ r by omega) with rfl | h3
        · rw [show (rsB rsC)[rD + 2]? = some (165, 16) from rfl, Option.map_some, Option.some.injEq,
            Prod.mk.injEq] at hb'
          obtain ⟨rfl, rfl⟩ := hb'
          rw [h165]
          exact .inl (inR _ hi)
        · rw [List.getElem?_eq_none (by show (rsB rsC).length ≤ r; exact h3)] at hb'
          cases hb')
      hm hpc (by simpa using hrsp) (fun _ hpre hdf => ⟨hpre, by omega, ⟨3, hrsi'.trans rfl⟩, hdf⟩)
      hrdi' (by decide) (fun p (hp : p.toNat % (reg st1.data .rsi).toNat = 0) _ => by rw [hrsi'] at hp; exact hp)
      (by rw [hpB, c916_rs]; decide) hok hcov
      fun σ σ' st2 hE hx hbuf hR2 hkb hla hkl hs2 hla1 hk1 hrsp1 hnew => ?_).mono fun _ h => .inl h
    set g2 := gC (σB e lf.S) [(.rax, 173)] [] env st2.data
    have h173 : g2 173 = reg st2.data .rax := by
      show gC _ [(.rax, 173)] [] env st2.data 173 = _
      simp [gC]
    refine ⟨?_, h173, st1.data, hR', hpc2, hE⟩
    have hx' : X907 σs m0 a g σ' st2.data := X907.keep hx hkb hkl fun ps hpb hle =>
      pairs_keep hpb hle hs2 fun q hq hin => pairs_call h hS8 hSr hA c907_rs c907_dirty hB.2.2.2.1 hx.1 hpb hla1 hk1
        hrsp1 hin hq
    refine ⟨hx'.congr fun j hj => hlow j (by omega), ?_, hla, ?_⟩
    · have hPL : blksPairs a g2 = blksPairs a g := by
        unfold blksPairs
        rw [LU_congr_lt fun i hi => hlow (d2 := st2.data) i (by omega)]
        rw [show g2 166 = g 166 from hlow 166 (by decide), show g2 167 = g 167 from hlow 167 (by decide)]
      rw [hPL, h173, show gbOf g2 = gbOf g from gbOf_congr (hlow 22 (by decide)) (hlow 26 (by decide))]
      exact NewB.of_malloc (X907.blksPL hx) hnew
    · rw [show g2 22 = g 22 from hlow 22 (by decide), show g2 26 = g 26 from hlow 26 (by decide), h173]
      rcases hnew with h0 | ⟨-, hnl⟩
      · exact .inl h0
      · rcases hbuf with h0 | hf
        · exact .inr (.inl h0)
        · exact .inr (.inr fun he' => hnl (he' ▸ hf.1))

/-- **The windows' `__rust_alloc`** from `c907`: `3360` bytes aligned to `8`, to `c916`, null or a new block. -/
theorem c907_step (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    (hSr : Sr + 8 ≤ S) (hal : RustAllocSpec rt Sr)
    (hw : walkOkBG c907 tgt907 f907 = true) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtQ cold rt S σs T pool wp cell sc a k tb m0 c907 (X907 σs m0 a) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      ∃ g, AtQ cold rt S σs T pool wp cell sc a k tb m0 c916 (X916 σs m0 a) g st2) st :=
  (c907_stepR (E := fun _ _ ↦ True) (R := fun _ ↦ False) hp h hS8 hSr
    (fun σ m hm ↦ (hal σ m hm).mono fun _ ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3, trivial⟩) hw hA).mono fun _ h ↦
      h.elim (fun ⟨g, hA⟩ ↦ ⟨g, { hA with p := hA.p.imp fun _ h ↦ h.1 }⟩) False.elim

/-- **The windows null, a failed allocation (`FailStop`, ghost 173 `0`); else a new block** (`c916`): to `c919`, the
windows region `rD + 3`. -/
theorem c916_stepF (hp : NativeRustcX64.Sym.PlacedBut 1856 code k) (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    (hw : walkOkBG c916 tgt916 f916 = true) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtQ cold rt S σs T pool wp cell sc a k tb m0 c916 (X916 σs m0 a) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtQ cold rt S σs T pool wp cell sc a k tb m0 c919 (X919 σs m0 a) g st2) ∨ Stp st2 ∨
        (FailStop st2 ∧ g 173 = 0)) st := by
  obtain ⟨⟨hB, -, -, h87⟩, -⟩ := id hA.p
  have hb : ∀ σ, X916 σs m0 a g σ st.data → BlksB σs m0 (c916.envAt k g st.data) [] g σ st.data :=
    fun σ hx => X829.blks hx.1.1
  have h165 : g 165 = addrOf ".LCPI325_1" := by
    rw [← lcpi1_base hA.m (by decide +kernel)]
    unfold Env.base
    rw [show (c916.envAt k g st.data).regions = c916.regions g from rfl, Cut.regions_get, c916_rs]
    rfl
  refine walkStepB hp hA hw fun lf hl hf st1 hh => ?_
  obtain ⟨hm, hc, hpc⟩ := hh
  unfold f916 at hf
  rcases Bool.or_eq_true _ _ |>.mp hf with hs | hf
  · obtain ⟨hs, hC⟩ := Bool.and_eq_true _ _ |>.mp hs
    have h0 : g 173 = 0 := zeroC_true (cond_of hc hC)
    exact (fail_leafB_raw hp hA (by rfl) hl hs hm hpc).mono fun _ h => .inr (.inr ⟨h, h0⟩)
  · simp only [Bool.and_eq_true] at hf
    obtain ⟨hE, hC⟩ := hf
    unfold edgeTo atI at hE
    simp only [Bool.and_eq_true, beq_iff_eq] at hE
    obtain ⟨⟨hs, hσ⟩, hpB⟩ := hE
    have hne : g 173 ≠ 0 := zeroC_false (cond_of hc hC)
    rcases leafOkB_cases hl with ⟨i, hs', hi, -⟩ | ⟨i, e, hs', hi, he, hok, hcov⟩ | ⟨l, e, hs', -⟩
    · rw [hs] at hs'
      cases hs'
      exact absurd hi (by decide)
    · rw [hs] at hs'
      cases hs'
      cases he
      rw [hs] at hpc
      unfold σAt at hσ
      unfold pAt at hpB
      rw [hs] at hσ hpB
      simp only [tgt916, Option.map_some, Option.getD_some] at hσ hpB
      set e : EdgeB := { B := c919 }
      set env := c916.envAt k g st.data
      have hg' : gOf (σB e lf.S) env = g := σIs_nil hσ _
      obtain ⟨-, hD, σ, hr, hbuf, hx⟩ := id hA.p
      have hw' := writes_of_edgeOk2 hok
      obtain ⟨hP1, hkb, hk1⟩ := runB_walk h hS8 hA c916_rs c916_dirty hB.2.2.2.1 hr hD hbuf (hb σ hx) hm hw'
      have hblk : Blk σs m0 (gbOf g) (g 173, 3360) σ st1.data ∧
          ∀ y ∈ blksPairs a g, 0 < y.2 → y ≠ (g 173, 3360) := by
        rcases hx.2.1 with h0 | ⟨hb1, hn1⟩
        · exact absurd h0 hne
        · exact ⟨hb1.keep hkb hb1.1.1.1, hn1⟩
      have hla : LiveApart σ st1.data.dmem := LiveApart.keep hx.2.2.1 hk1
      have hPL := X907.blksPL hx.1
      have hfr : Fresh2 m0 st1.data (OutP a (tb + addrOf inTaskDtpoffLabel) m0) c919
          (gOf (σB e lf.S) env) (pB (σB e lf.S) [] c916 e.B) := by
        rw [hpB, hg']
        refine fresh2_freshB (outP_ok h hS8) (B := c919) (p := rD + 3) rfl
          (by show rD + 3 ∈ [rD, rD + 1] ++ [rD + 3]; decide) (x := (g 173, 3360))
          (by rw [Cut.regions_get, c919_rs]; rfl) hblk.1.1 hla fun r2 b2 n2 hne2 hb2 => ?_
        have hb2' := hb2
        rw [Cut.regions_get, c919_rs] at hb2'
        rcases (show r2 < rD ∨ r2 = rD ∨ r2 = rD + 1 ∨ r2 = rD + 2 ∨ rD + 3 < r2 by omega) with
          hr2 | rfl | rfl | rfl | hr2
        · refine .inl ⟨?_, fun j hj => ?_⟩
          · rw [rsB_lt _ (by omega), rsS2_lt _ _ hr2] at hb2'
            obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.mp hb2'
            rw [← (Prod.mk.inj he).2]
            exact (rsD_ok q (List.mem_of_getElem? hq)).2
          · have hrb : env.regions[r2]? = some (b2, n2) := by
              show (c916.regions g)[r2]? = _
              rw [Cut.regions_get, c916_rs, rsB_lt _ (by omega)]
              rw [rsB_lt _ (by omega)] at hb2'
              exact hb2'
            exact rsD_start h hS8 hA (rest := (rsS2 true true).drop rD ++ rsC)
              (by rw [c916_rs]; exact rsB_eq rsC) rfl ⟨hB.2.1, hB.2.2.1, hB.2.2.2.1⟩ h87 hr2 hrb hj
        · rw [show (rsB rsWin)[rD]? = some (98, 864) from rfl, Option.map_some,
            Option.some.injEq, Prod.mk.injEq] at hb2'
          obtain ⟨rfl, rfl⟩ := hb2'
          have hv := hPL.1 (g 98, 864) (by simp [blksPairs, LU, LO, L1]) (by simp)
          exact .inr ⟨(hv.keep hkb hv.1.1.1).1.1.1, hblk.2 _ (by simp [blksPairs, LU, LO, L1]) (by simp)⟩
        · rw [show (rsB rsWin)[rD + 1]? = some (99, 648) from rfl, Option.map_some,
            Option.some.injEq, Prod.mk.injEq] at hb2'
          obtain ⟨rfl, rfl⟩ := hb2'
          have hv := hPL.1 (g 99, 648) (by simp [blksPairs, LU]) (by simp)
          exact .inr ⟨(hv.keep hkb hv.1.1.1).1.1.1, hblk.2 _ (by simp [blksPairs, LU]) (by simp)⟩
        · rw [show (rsB rsWin)[rD + 2]? = some (165, 16) from rfl, Option.map_some,
            Option.some.injEq, Prod.mk.injEq, h165] at hb2'
          obtain ⟨rfl, rfl⟩ := hb2'
          refine .inl ⟨by decide, fun j hj => ?_⟩
          have hq := quiet_rod h hS8 lcpi1_rod (inR _ hj) ((lcpi1_ok h hS8).2.1 j hj)
          exact ⟨hq.own, hq.some⟩
        · rw [List.getElem?_eq_none (by show (rsB rsWin).length ≤ r2; exact hr2)] at hb2'
          cases hb2'
      refine .done _ (.inl ⟨_, edgeB (e := e) (X := X916 σs m0 a) (X' := X919 σs m0 a)
        (xs := rsC) (ys := rsWin) (dx := []) (ax := alC) (bx := []) h hS8 c916_rs
        c916_dirty c916_alookup c916_dirtyIn c919_rs c919_bounds c919_aliases hA hb hm hpc
        (fun _ h => absurd h List.not_mem_nil) hok hcov hfr ?_ (fun _ h => absurd h List.not_mem_nil)
        fun σ' _ hx' hkb' hk' => ?_⟩)
      · intro q hq
        simp only [alC, List.mem_singleton] at hq
        subst hq
        show addrOf ".LCPI325_1" = ((c919.regions _)[rD + 2]?.map (·.1)).getD 0 + BitVec.ofInt 64 0
        rw [Cut.regions_get, c919_rs, show (rsB rsWin)[rD + 2]? = some (165, 16) from rfl, Option.map_some,
          Option.map_some, Option.getD_some, hg', h165]
        simp
      rw [hg']
      obtain ⟨hx907, hnew, hla', hg22⟩ := hx'
      have hx907' : X907 σs m0 a g σ' st1.data := X907.keep hx907 hkb' (fun _ h => h) fun ps hpb hle =>
        pairsB_walk h hS8 hA c916_rs c916_dirty hB.2.2.2.1 hx907.1 hpb hle
          (fun _ ⟨_, ht, _⟩ => absurd ht List.not_mem_nil) hm hw'
      refine ⟨hx907', ?_, hg22.resolve_left hne⟩
      exact (hnew.keep hkb' (fun _ h => h)).add ((X907.blksPL hx907).keep hkb' (fun _ h => h)) hne
        (LiveApart.keep hla' hk')
    · rcases hs' with hs' | hs' <;> rw [hs] at hs' <;> cases hs'

/-- **The windows null, a stop; else a new block** (`c916`): to `c919`, the windows region `rD + 3`. -/
theorem c916_step [StopOk Stp a] (hp : NativeRustcX64.Sym.PlacedBut 1856 code k)
    (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hS8 : 8 ≤ S)
    (hw : walkOkBG c916 tgt916 f916 = true) {g : Nat → BitVec 64} {st : MachineState}
    (hA : AtQ cold rt S σs T pool wp cell sc a k tb m0 c916 (X916 σs m0 a) g st) :
    Eventually (step1 Host.exe) (fun st2 =>
      (∃ g, AtQ cold rt S σs T pool wp cell sc a k tb m0 c919 (X919 σs m0 a) g st2) ∨ Stp st2) st :=
  failOld a (c916_stepF hp h hS8 hw hA)

end

end

end ProverAsm.Layout.X64.Build
