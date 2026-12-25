module

public import ProverAsm.Layout.X64.Build.S2BScanA

/-!
# `split_stack` (S2), its placements: a call from a cut of the placements

The placements' cuts call `malloc` (the pairs' first block) and `do_reserve_and_handle` (the pairs' `Vec` full). A
cut of the placements has regions past the allocations' (`rsB xs`): a call needs each of their bytes none of the
runtime's and off the callees' stack (`ExtraOff`).

- `rsB_off`: a byte of a cut of the placements' regions, none of the runtime's and off the callees' stack;
- `allocB`: an allocator's call (`malloc`, `__rust_alloc`) from a cut of the placements.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σs : RtState} {T : Nat}
  {pool wp cell tb : BitVec 64} {sc : Scratches} {a : BuildArgs} {m0 : MachineData}
  {R : RtState → MachineData → Prop} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
  {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState}

/-- The regions of `A` past the allocations', each byte none of the runtime's at `σ` and off the callees' stack. -/
def ExtraOff (S : Nat) (m0 : MachineData) (env : Env) (σ : RtState) : Prop :=
  ∀ r, rD + 2 ≤ r → ∀ b n, env.regions[r]? = some (b, n) → ∀ i < n,
    ¬ σ.own (b + BitVec.ofNat 64 i) ∧ ¬ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) (b + BitVec.ofNat 64 i)

/-- **A byte of a cut of the placements' regions** is none of the runtime's at a state `R` holds of whose live blocks
are apart, and off the callees' stack. -/
theorem rsB_off [Fact (2 ≤ T)] (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R) (hA : At2 k m0 8 Out H A P g st)
    {xs : List (Nat × Nat)} (hAr : A.rs = rsB xs) (hAl : A.labels = labs1)
    (hg : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧
      g 56 = tb + addrOf inTaskDtpoffLabel)
    (h83 : g 83 = pool) (h87 : g 87 = addrOf ".LCPI325_0") {σ : RtState} {d : MachineData} (hr : R σ d)
    (hla : LiveApart σ d.dmem) (hb : VecBlks σs T sc m0 true true g σ d)
    (hx : ExtraOff S m0 (A.envAt k g st.data) σ)
    {r : Nat} {b : BitVec 64} {n : Nat} (hrb : (A.envAt k g st.data).regions[r]? = some (b, n)) {j : Nat}
    (hj : j < n) :
    ¬ σ.own (b + BitVec.ofNat 64 j) ∧ ¬ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) (b + BitVec.ofNat 64 j) := by
  have hrb' := hrb
  rw [show (A.envAt k g st.data).regions = A.regions g from rfl, Cut.regions_get, hAr] at hrb'
  have fresh : ∀ {x : BitVec 64 × Nat}, Blk σs T sc m0 (gbOf g) x σ d → b = x.1 → n = x.2 →
      ¬ σ.own (b + BitVec.ofNat 64 j) ∧ ¬ InRange (rspOf m0 - BitVec.ofNat 64 S) (S - 8) (b + BitVec.ofNat 64 j) := by
    rintro x hf rfl rfl
    exact ⟨hla.1 _ hf.1.1.1 j hj, (fresh_off h hS8 (fun _ h => absurd h List.not_mem_nil) hf.1 (inR _ hj)).1⟩
  rcases (show r < rD ∨ r = rD ∨ r = rD + 1 ∨ rD + 2 ≤ r by omega) with hlt | rfl | rfl | hlt
  · exact rsD_off h hS8 hRO hA (rest := (rsS2 true true).drop rD ++ xs) (by rw [hAr]; exact rsB_eq xs) hAl hg h83
      h87 hr hlt hrb hj
  · rw [rsB_lt xs (by omega), show (rsS2 true true)[rD]? = some (98, 864) from rfl, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hrb'
    obtain ⟨rfl, rfl⟩ := hrb'
    exact fresh (hb.1 rfl) rfl rfl
  · rw [rsB_lt xs (by omega), show (rsS2 true true)[rD + 1]? = some (99, 648) from rfl, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hrb'
    obtain ⟨rfl, rfl⟩ := hrb'
    exact fresh (hb.2 rfl) rfl rfl
  · exact hx r hlt b n hrb j hj

/-- A cut of the placements reached with the outer memory and the unmapped bytes as its own: `AtB`. -/
theorem atB_of {X : (Nat → BitVec 64) → RtState → MachineData → Prop}
    (h2 : At2 k m0 8 (OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0)
      (fun _ a => OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a ∨ Unm m0 a) A
      (PA R X σs T pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0) g st) :
    AtB (k := k) S σs T pool wp tb sc m0 R A X g st := by
  refine ⟨h2.pc, h2.fixed, h2.wf, h2.m, h2.kept, h2.frame.mono fun a ha => ?_, h2.outer, h2.born, h2.p⟩
  rcases ha with h1 | (h1 | h1) | h1 | h1
  · exact .inl h1
  · exact .inr (.inr (.inl h1))
  · exact .inr (.inr (.inr h1))
  · exact .inr (.inr (.inl h1))
  · exact .inr (.inr (.inr h1))

/-- **An allocator's call from a cut of the placements** (`l`, with the precondition `Pre` and a postcondition
`Allocated` of `rdi` bytes), of `n > 0` bytes, returning at `B` (`A.ret`) with the result ghost `res`: null, or a
block of `n` bytes handed out along the fragment, none of `TABLES`' buffers, and not live before. -/
theorem allocB [Fact (2 ≤ T)] (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {Sr : Nat} (hSr : Sr + 8 ≤ S) {l : Label} {Pre : RtState → MachineData → Prop}
    {al : MachineData → BitVec 64 → Prop}
    (hspec : ∀ σ, Spec (Kraken.label! l) (Pre σ) (fun m m' => (∃ σ', Allocated rt Sr σ σ' m m' (reg m' .rax)
      (reg m .rdi).toNat (al m)) ∧ m'.df = false))
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R) {B : Cut2}
    {xs ys : List (Nat × Nat)} {dx : List (Nat × Nat × Nat)} {ax : List (Sym × Nat × Int)}
    (hAr : A.rs = rsB xs) (hAd : A.dirty = dirtyS2 true true ++ dx) (hAl : A.labels = labs1)
    (hAa : A.aliases.lookup inTaskS = some (4, 0)) (hin : dirtyIn A = true) (hBr : B.rs = rsB ys)
    (hBb : B.bounds = boundsD ++ []) (hBa : B.aliases = aliasD ++ ax)
    (hBi : B.i = A.ret) {res : Nat} (hres : 93 ≤ res) {lf : Leaf} {σl : List (Nat × Sym)}
    (hσ : ∀ q ∈ σl, 93 ≤ q.1)
    (hax : ∀ (d2 : MachineData), ∀ q ∈ ax,
      q.1.eval (B.envAt k (gC σl [(.rax, res)] [] (A.envAt k g st.data) d2) d2) =
        (B.envAt k (gC σl [(.rax, res)] [] (A.envAt k g st.data) d2) d2).base q.2.1 + BitVec.ofInt 64 q.2.2)
    {X X' : (Nat → BitVec 64) → RtState → MachineData → Prop}
    (hA : AtB (k := k) S σs T pool wp tb sc m0 R A X g st)
    (hb : ∀ σ, X g σ st.data → BlksB σs T sc m0 (A.envAt k g st.data) dx g σ st.data)
    (hxo : ∀ σ, R σ st1.data → X g σ st.data → ExtraOff S m0 (A.envAt k g st.data) σ)
    (hm : Match (A.envAt k g st.data) lf.S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l A.ret)) (hrsp : lf.S.reg .rsp = some (.ptr 0 0))
    (hpre : ∀ σ, RtPre rt Sr σ st1.data → st1.data.df = false → Pre σ st1.data)
    {n : Nat} (hrdi : (reg st1.data .rdi).toNat = n) (hn : 0 < n) (hal8 : ∀ p, al st1.data p → Al8 (p, n))
    {p : Nat} (hp : B.rs.length ≤ p)
    (hok : callOk2 σl [(.rax, res)] [] A B p lf.S (limS2 A) [] [] = true)
    (hcov : (covL A p (A.dirty ++ [])).all (covered σl (exOf [(.rax, res)] []) A B) = true)
    (hX : ∀ σ σ' (st2 : MachineState), X g σ st.data →
      (g 26 = 0 ∨ ProverAsm.Commit.X64.Keep.FreshK σs σ m0 (g 22, 8 * (g 26).toNat) st.data) → R σ' st2.data →
      KeepsB σs T sc m0 σ σ' st.data st2.data → gPowBlocks st2.data.dmem = gPowBlocks st.data.dmem →
      LiveApart σ' st2.data.dmem → (∀ y ∈ σ.live, y ∈ σ'.live) →
      SameOutside st.data.dmem st2.data.dmem (fun q => InLim (A.envAt k g st.data) (limS2 A) q ∨
        σ.own q ∨ scratch st1.data Sr q ∨ (st1.data.dmem.get? q).isNone) →
      LiveApart σ st1.data.dmem → Kept st.data.dmem st1.data.dmem → rspOf st1.data = Fragment.fragBase m0 →
      (reg st2.data .rax = 0 ∨
        (Blk σs T sc m0 (gbOf g) (reg st2.data .rax, n) σ' st2.data ∧ (reg st2.data .rax, n) ∉ σ.live)) →
      X' (gC σl [(.rax, res)] [] (A.envAt k g st.data) st2.data) σ' st2.data) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g, AtB (k := k) S σs T pool wp tb sc m0 R B X' g st2) st1 := by
  obtain ⟨⟨⟨hB, σ, ⟨⟨hr, hG0⟩, hx⟩, hbuf⟩, -⟩, h83, -, -, h87⟩ := id hA.p
  have hg56 : g 56 = tb + addrOf inTaskDtpoffLabel := hB.2.2.2.1
  have hrs : A.rs[0]? = some (17, 2896) := by rw [hAr, rsB_lt _ (by decide)]; rfl
  have hstk := h.rtPre.1
  have hw := writes_of_callOk2 hok
  have hbx := hb σ hx
  obtain ⟨hr1, hkb1, hk, hgp1⟩ := runB_walk h hS8 hRO hA hAr hAd hg56 hr hbx.1 hbx.2 hm hw
  have hG1 := gbuf_walkB h hS8 hA hAr hAd hg56 hbx.1 hbx.2 hG0 hbuf hm hw
  have hbuf1 : g 26 = 0 ∨ ProverAsm.Commit.X64.Keep.FreshK σs σ m0 (g 22, 8 * (g 26).toNat) st1.data :=
    hbuf.imp id fun hf => hf.keep hf.1 hk
  have hs1 := hm.sameOutside_within hA.wf hw
  have hb1 := hbx.1.keep hkb1 (fun _ h => h) hgp1
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk
  have hrsp1 := ProverAsm.Commit.X64.Keep.rsp_frag hA hrs hm hrsp
  have hpre1 := hRO.pre hr1 hk0 hrsp1 hSr
  have hla1 : LiveApart σ st1.data.dmem := hpre1.2.2.1
  have he : ∀ {d2 : MachineData}, ∀ j < 93, gC σl [(.rax, res)] [] (A.envAt k g st.data) d2 j = g j :=
    fun {d2} j hj => (gC_gok _ _ _ _ d2 j (by simp [exOf]; omega)).trans (gOf_low hσ _ hj)
  refine (At2.call (B := B) (σ := σl) (res := [(.rax, res)]) (resM := []) (p := p)
      (lim := limS2 A) (clim := []) (cp := [])
      (Rc := fun q => σ.own q ∨ scratch st1.data Sr q ∨ (st1.data.dmem.get? q).isNone)
      (H' := fun _ a => OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a ∨ Unm m0 a)
      (P' := PA R X' σs T pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0)
      hA hm hpc (hspec σ) (hpre σ hpre1 (hm.df.trans hB.1)) hBi hok fun st2 hq => ?_).mono
      fun _ h2 => ⟨_, atB_of h2⟩
  obtain ⟨⟨σ', hpost, hres'⟩, hdf2⟩ := hq
  have hkl : KeepsLive σ σ' := fun b hb => by
    rcases hres' with ⟨-, hl⟩ | ⟨-, -, -, hl⟩ <;> rw [hl] <;> simp [hb]
  have hng : NoGift σ σ' st1.data := fun q hq =>
    (hpost.2.2.2.2.1 q hq).imp_right fun h => h.resolve_right id
  have hG : ∀ q, (fun _ => False) q → Fragment.InFrag m0 2888 q := fun _ h => h.elim
  have hrdi' : (reg st1.data .rdi).toNat = n := hrdi
  have hxo1 := hxo σ hr1 hx
  refine ⟨CallEff.of_rtpost_in hpost hk0
      (fun _ ha => (hRO.own hr1 ha).imp_right fun h => h.resolve_right fun ⟨_, hm, _⟩ => List.not_mem_nil hm)
      (fun _ ha => .inl (outB_below h hS8 (Fragment.callee_scratch hstk hSr hrsp1 ha).1)) (fun _ h => h.elim)
      (fun r b n hr i hi => hk _ (hA.wf.mapped r b n hr i hi)) (fun r b n hrb i hi hh => ?_),
    fun c hc => absurd hc List.not_mem_nil, fresh2_none hp, ?_, ?_, fun q hq => ?_, ?_⟩
  · obtain ⟨ho, hbel⟩ := rsB_off h hS8 hRO hA hAr hAl ⟨hB.2.1, hB.2.2.1, hg56⟩ h83 h87 hr1 hla1 hb1 hxo1 hrb hi
    exact hh.elim ho fun hs => hbel (Fragment.callee_scratch hstk hSr hrsp1 hs).1
  · intro q hq
    rw [hBa] at hq
    rcases List.mem_append.mp hq with hq | hq
    swap
    · exact hax _ q hq
    exact aliasD_at hA (by rw [hAr]; exact rsB_eq xs) hAa (by rw [hBr]; exact rsB_eq ys)
      (fun j hj => he j (by omega)) ((he 87 (by omega)).trans h87) _ q hq
  · intro q hq
    rw [hBb, List.append_nil] at hq
    exact boundsD_at (B := { B with bounds := boundsD }) h hA (by rw [hBr, rsB_lt _ (by decide)]; rfl)
      (by rw [hBr, rsB_lt _ (by decide)]; rfl) rfl (he 17 (by omega)) ((he 87 (by omega)).trans h87) _ q hq
  · rcases hq with hq | hq
    · have hq' : InLim (A.envAt k g st.data) (A.dirty ++ []) q := by
        rw [List.append_nil]
        rcases inLim_append.mp hq with hq | ⟨t, ht, hr⟩
        · rcases inLim_append.mp hq with hq | ⟨t, ht, hr⟩
          · exact hq
          · exact ⟨t, (List.mem_filter.mp ht).1, hr⟩
        · exact absurd ht List.not_mem_nil
      rcases covL_spec hA hin (gC_gok _ _ _ _ st2.data) (fun t ht => by rwa [List.append_nil] at ht) hcov hq' with
        h1 | h1 | h1
      · exact .inl h1
      · exact .inr (.inl (.inl h1))
      · exact .inr (.inl (.inr h1))
    · exact .inr (.inr hq.elim)
  · have hnew : ∀ b ∈ σ'.live, b ∉ σ.live → Handed Sr σ σ' (fun _ => False) st1.data st2.data b.1 b.2 :=
      fun b hb hnb => by
        rcases hres' with ⟨-, hl⟩ | ⟨-, hH, -, hl⟩
        · rw [hl] at hb
          exact absurd hb hnb
        · rw [hl] at hb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact hH
          · exact absurd hb hnb
    obtain ⟨hR', hkb2⟩ := hRO.call hSr hr1 hk0 hrsp1 hpost hng hkl hnew hG
    have hgp2 := gPow_call h hS8 hRO (fun _ h => absurd h List.not_mem_nil) hSr hr1 hrsp1 hpost (fun _ h => h.elim)
    have hs2 : SameOutside st.data.dmem st2.data.dmem (fun q => InLim (A.envAt k g st.data) (limS2 A) q ∨
        σ.own q ∨ scratch st1.data Sr q ∨ (st1.data.dmem.get? q).isNone) := fun q hq => by
      rw [hpost.2.2.2.1 q fun hw => hq (.inr (hw.imp_right fun hw => hw.imp_right fun hw =>
        hw.elim (fun hg => hg.elim) id)), hs1 q fun hw => hq (.inl hw)]
      rfl
    have hG2 : GBuf g st2.data := gbuf_call h hS8 hSr hG1 hbuf1 hla1 hrsp1 hpost fun _ h => h.elim
    refine PR.move hA.p (fun j hj => he j (by omega)) (hdf2.trans hB.1.symm)
      ⟨⟨hR', gbuf_congr hG2 (he 22 (by omega)) (he 26 (by omega))⟩, hX σ σ' st2 hx hbuf hR'
      (hkb1.trans hkb2 fun _ h => h) (hgp2.trans hgp1) hpost.2.2.1 hkl hs2 hla1 hk hrsp1 ?_⟩
      (hbuf.imp id fun hf => hf.keep (hkl _ hf.1) (hk.trans hpost.1.2))
    rcases hres' with ⟨h0, -⟩ | ⟨-, hH, hal, hl⟩
    · exact .inl h0
    · rw [hrdi'] at hH
      have hmem : (reg st2.data .rax, n) ∈ σ'.live := by rw [hl, hrdi']; exact List.mem_cons_self
      exact .inr ⟨⟨hRO.handed hSr hr1 hk0 hrsp1 hpost hH hmem hn hG,
        handed_notGPow h hS8 hRO (fun _ h => absurd h List.not_mem_nil) hSr hr1 hk0 hrsp1 hpost
          (fun _ h => h.elim) hH hn, gb_apart_new hbuf1 hkl hpost.2.2.1 hmem (handed_new hla1 hH hn),
          hal8 _ hal⟩, handed_new hla1 hH hn⟩

/-- **`free` of a block `y` from a cut of the placements**, returning at `B` (`A.ret`): the runtime takes `y` back,
the others stay live. -/
theorem freeB [Fact (2 ≤ T)] (h : BuildPre rt S σs T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    {Sr : Nat} (hSr : Sr + 8 ≤ S) (hfree : FreeSpec rt Sr)
    (hRO : RunOk rt S σs T pool wp cell sc (tb + addrOf inTaskDtpoffLabel) m0 [] R) {B : Cut2}
    {xs ys : List (Nat × Nat)} {dx : List (Nat × Nat × Nat)} {ax : List (Sym × Nat × Int)}
    (hAr : A.rs = rsB xs) (hAd : A.dirty = dirtyS2 true true ++ dx) (hAl : A.labels = labs1)
    (hAa : A.aliases.lookup inTaskS = some (4, 0)) (hin : dirtyIn A = true) (hBr : B.rs = rsB ys)
    (hBb : B.bounds = boundsD ++ []) (hBa : B.aliases = aliasD ++ ax)
    (hBi : B.i = A.ret) {lf : Leaf} {σl : List (Nat × Sym)} (hσ : ∀ q ∈ σl, 93 ≤ q.1)
    (hax : ∀ (d2 : MachineData), ∀ q ∈ ax,
      q.1.eval (B.envAt k (gC σl [] [] (A.envAt k g st.data) d2) d2) =
        (B.envAt k (gC σl [] [] (A.envAt k g st.data) d2) d2).base q.2.1 + BitVec.ofInt 64 q.2.2)
    {X X' : (Nat → BitVec 64) → RtState → MachineData → Prop}
    (hA : AtB (k := k) S σs T pool wp tb sc m0 R A X g st)
    (hb : ∀ σ, X g σ st.data → BlksB σs T sc m0 (A.envAt k g st.data) dx g σ st.data)
    (hxo : ∀ σ, R σ st1.data → X g σ st.data → ExtraOff S m0 (A.envAt k g st.data) σ)
    (hm : Match (A.envAt k g st.data) lf.S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "free" A.ret)) (hrsp : lf.S.reg .rsp = some (.ptr 0 0))
    {y : BitVec 64 × Nat} (hrdi : reg st1.data .rdi = y.1)
    (hy : ∀ σ, X g σ st.data → Blk σs T sc m0 (gbOf g) y σ st.data ∧ (g 26 = 0 ∨ y ≠ (g 22, 8 * (g 26).toNat)) ∧
      ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
        ¬ InRange y.1 y.2 (b + BitVec.ofNat 64 i))
    {p : Nat} (hp : B.rs.length ≤ p)
    (hok : callOk2 σl [] [] A B p lf.S (limS2 A) [] [] = true)
    (hcov : (covL A p (A.dirty ++ [])).all (covered σl (exOf [] []) A B) = true)
    (hX : ∀ σ σ' (st2 : MachineState), X g σ st.data → R σ' st2.data →
      KeepsB σs T sc m0 σ σ' st.data st2.data → gPowBlocks st2.data.dmem = gPowBlocks st.data.dmem →
      σ'.live = σ.live.erase y →
      SameOutside st.data.dmem st2.data.dmem (fun q => InLim (A.envAt k g st.data) (limS2 A) q ∨
        σ.own q ∨ scratch st1.data Sr q ∨ InRange y.1 y.2 q ∨ (st1.data.dmem.get? q).isNone) →
      SameOutside st1.data.dmem st2.data.dmem (fun q =>
        σ.own q ∨ scratch st1.data Sr q ∨ InRange y.1 y.2 q ∨ (st1.data.dmem.get? q).isNone) →
      LiveApart σ st1.data.dmem → Kept st.data.dmem st1.data.dmem → rspOf st1.data = Fragment.fragBase m0 →
      X' (gC σl [] [] (A.envAt k g st.data) st2.data) σ' st2.data) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g, AtB (k := k) S σs T pool wp tb sc m0 R B X' g st2) st1 := by
  obtain ⟨⟨⟨hB, σ, ⟨⟨hr, hG0⟩, hx⟩, hbuf⟩, -⟩, h83, -, -, h87⟩ := id hA.p
  have hg56 : g 56 = tb + addrOf inTaskDtpoffLabel := hB.2.2.2.1
  have hrs : A.rs[0]? = some (17, 2896) := by rw [hAr, rsB_lt _ (by decide)]; rfl
  have hstk := h.rtPre.1
  have hw := writes_of_callOk2 hok
  have hbx := hb σ hx
  obtain ⟨hyB, hyg, hyr⟩ := hy σ hx
  obtain ⟨hr1, hkb1, hk, hgp1⟩ := runB_walk h hS8 hRO hA hAr hAd hg56 hr hbx.1 hbx.2 hm hw
  have hG1 := gbuf_walkB h hS8 hA hAr hAd hg56 hbx.1 hbx.2 hG0 hbuf hm hw
  have hbuf1 : g 26 = 0 ∨ ProverAsm.Commit.X64.Keep.FreshK σs σ m0 (g 22, 8 * (g 26).toNat) st1.data :=
    hbuf.imp id fun hf => hf.keep hf.1 hk
  have hs1 := hm.sameOutside_within hA.wf hw
  have hb1 := hbx.1.keep hkb1 (fun _ h => h) hgp1
  have hy1 := hyB.keep hkb1 hyB.1.1.1 hgp1
  have hk0 : Kept m0.dmem st1.data.dmem := hA.kept.trans hk
  have hrsp1 := ProverAsm.Commit.X64.Keep.rsp_frag hA hrs hm hrsp
  have hpre1 := hRO.pre hr1 hk0 hrsp1 hSr
  have hla1 : LiveApart σ st1.data.dmem := hpre1.2.2.1
  have he : ∀ {d2 : MachineData}, ∀ j < 93, gC σl [] [] (A.envAt k g st.data) d2 j = g j :=
    fun {d2} j hj => (gC_gok _ _ _ _ d2 j (by simp [exOf])).trans (gOf_low hσ _ hj)
  have hPc : FreePre rt Sr σ y.2 st1.data ∧ st1.data.df = false :=
    ⟨⟨hpre1, .inr (hrdi ▸ ⟨hy1.1.1.1, hy1.1.1.2.2.1, hy1.1.1.2.2.2.1⟩)⟩, hm.df.trans hB.1⟩
  refine (At2.call (B := B) (σ := σl) (res := []) (resM := []) (p := p)
      (lim := limS2 A) (clim := []) (cp := [])
      (Rc := fun q => σ.own q ∨ scratch st1.data Sr q ∨ InRange y.1 y.2 q ∨ (st1.data.dmem.get? q).isNone)
      (H' := fun _ a => OutB S σs pool wp T sc (tb + addrOf inTaskDtpoffLabel) m0 a ∨ Unm m0 a)
      (P' := PA R X' σs T pool wp k tb (tb + addrOf inTaskDtpoffLabel) m0)
      hA hm hpc (hfree σ y.2) hPc hBi hok fun st2 hq => ?_).mono
      fun _ h2 => ⟨_, atB_of h2⟩
  obtain ⟨⟨σ', hpost⟩, hdf2⟩ := hq
  rcases hpost with ⟨h0, -⟩ | ⟨-, hpost, hlive⟩
  · exact absurd (hrdi ▸ h0) (hla1.2.2 _ hy1.1.1.1).2.2.1
  rw [hrdi] at hpost hlive
  have hxo1 := hxo σ hr1 hx
  refine ⟨CallEff.of_rtpost hpost hk0
      (fun _ ha => (hRO.own hr1 ha).imp_right fun h => h.resolve_right fun ⟨_, hm, _⟩ => List.not_mem_nil hm)
      (fun _ ha => .inl (outB_below h hS8 (Fragment.callee_scratch hstk hSr hrsp1 ha).1))
      (fun q hq => by
        obtain ⟨j, hj, rfl⟩ := inRange_eq hq
        rcases hyB.1.1.2.2.2.2 j hj with ho | hu | hl
        · exact .inl (outB_own h hS8 ho)
        · exact .inr hu
        · exact .inl (line_outB h hl))
      (fun r b n hr i hi => hk _ (hA.wf.mapped r b n hr i hi)) (fun r b n hrb i hi hh => ?_),
    fun c hc => absurd hc List.not_mem_nil, fresh2_none hp, ?_, ?_, fun q hq => ?_, ?_⟩
  · obtain ⟨ho, hbel⟩ := rsB_off h hS8 hRO hA hAr hAl ⟨hB.2.1, hB.2.2.1, hg56⟩ h83 h87 hr1 hla1 hb1 hxo1 hrb hi
    rcases hh with hh | hh | hh
    · exact ho hh
    · exact hbel (Fragment.callee_scratch hstk hSr hrsp1 hh).1
    · exact hyr r b n hrb i hi hh
  · intro q hq
    rw [hBa] at hq
    rcases List.mem_append.mp hq with hq | hq
    swap
    · exact hax _ q hq
    exact aliasD_at hA (by rw [hAr]; exact rsB_eq xs) hAa (by rw [hBr]; exact rsB_eq ys)
      (fun j hj => he j (by omega)) ((he 87 (by omega)).trans h87) _ q hq
  · intro q hq
    rw [hBb, List.append_nil] at hq
    exact boundsD_at (B := { B with bounds := boundsD }) h hA (by rw [hBr, rsB_lt _ (by decide)]; rfl)
      (by rw [hBr, rsB_lt _ (by decide)]; rfl) rfl (he 17 (by omega)) ((he 87 (by omega)).trans h87) _ q hq
  · rcases hq with hq | hq
    · have hq' : InLim (A.envAt k g st.data) (A.dirty ++ []) q := by
        rw [List.append_nil]
        rcases inLim_append.mp hq with hq | ⟨t, ht, hr⟩
        · rcases inLim_append.mp hq with hq | ⟨t, ht, hr⟩
          · exact hq
          · exact ⟨t, (List.mem_filter.mp ht).1, hr⟩
        · exact absurd ht List.not_mem_nil
      rcases covL_spec hA hin (gC_gok _ _ _ _ st2.data) (fun t ht => by rwa [List.append_nil] at ht) hcov hq' with
        h1 | h1 | h1
      · exact .inl h1
      · exact .inr (.inl (.inl h1))
      · exact .inr (.inl (.inr h1))
    · exact .inr (.inr hq.elim)
  · obtain ⟨hR', hkb2⟩ := hRO.free hSr hr1 hk0 hrsp1 hy1.1 hy1.2.1 hpost hlive
    have hgp2 := gPow_call h hS8 hRO (fun _ h => absurd h List.not_mem_nil) hSr hr1 hrsp1 hpost
      fun q hq => .inr (.inl ⟨_, hy1.1, hq⟩)
    have hs2 : SameOutside st.data.dmem st2.data.dmem (fun q => InLim (A.envAt k g st.data) (limS2 A) q ∨
        σ.own q ∨ scratch st1.data Sr q ∨ InRange y.1 y.2 q ∨ (st1.data.dmem.get? q).isNone) := fun q hq => by
      rw [hpost.2.2.2.1 q fun hw => hq (.inr hw), hs1 q fun hw => hq (.inl hw)]
      rfl
    have hkeep : ∀ x ∈ σ.live, x ≠ y → x ∈ σ'.live := fun x hx hne' => by
      rw [hlive]
      exact (List.mem_erase_of_ne hne').mpr hx
    have hG2 : GBuf g st2.data :=
      gbuf_call h hS8 hSr hG1 hbuf1 hla1 hrsp1 hpost fun q hq => .inr ⟨y, hyB.2.2.1, hq⟩
    refine PR.move hA.p (fun j hj => he j (by omega)) (hdf2.trans hB.1.symm)
      ⟨⟨hR', gbuf_congr hG2 (he 22 (by omega)) (he 26 (by omega))⟩, hX σ σ' st2 hx hR'
      (hkb1.trans hkb2 fun _ h => h) (hgp2.trans hgp1) hlive hs2 hpost.2.2.2.1 hla1 hk hrsp1⟩
      (hbuf.elim .inl fun hf => hyg.elim .inl fun hne =>
        .inr (hf.keep (hkeep _ hf.1 (Ne.symm hne)) (hk.trans hpost.1.2)))

end

end

end ProverAsm.Layout.X64.Build
