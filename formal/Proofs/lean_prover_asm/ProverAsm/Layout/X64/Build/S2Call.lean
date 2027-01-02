module

public import ProverAsm.Layout.X64.Build.S2Kit
public import ProverAsm.Runtime.X64.CallRule

/-!
# `split_stack` (S2): an allocator's call and `free` from a cut (x86-64)

- `allocP`: a call of an allocator that returns at the cut `B`: null, or a block handed out along the fragment that
  was not live before.
- `freeP`: `free` of such a block, which none of the cut's regions holds.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt₀ rt : Runtime} {S Sr : Nat} {σs : RtState} {T : Nat} {cold : Option Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches}
  {a : BuildArgs} {m0 : MachineData} {Out : BitVec 64 → Prop} {A B : Cut2} {g : Nat → BitVec 64} {st st1 : MachineState}
  {X X' : (Nat → BitVec 64) → RtState → MachineData → Prop} {rA rB : List (Nat × Nat)} {ax : List (Sym × Nat × Int)}

/-- **An allocator's call** (`l`, with the precondition `Pre` and a postcondition `Allocated` of `rdi` bytes, and `E`),
of `n > 0` bytes, returning at `B` (`A.ret`) with the result ghost `res`: null, or a block of `n` bytes handed out along
the fragment, not live before; `E` of the call's entry and return.
-/
theorem allocPR (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hSr : Sr + 8 ≤ S)
    (hO : OutOk S σs m0 Out) {l : Label}
    {Pre : RtState → MachineData → Prop} {al : MachineData → BitVec 64 → Prop} {E : MachineData → MachineData → Prop}
    (hspec : ∀ σ, Spec (Kraken.label! l) (Pre σ) (fun m m' => ((∃ σ', Allocated rt Sr σ σ' m m' (reg m' .rax)
        (reg m .rdi).toNat (al m) Host.refuses) ∧
      m'.df = false) ∧ E m m'))
    (hAr : A.rs = rsD ++ rA) (hAl : A.labels = labs1) (hAa : A.aliases.lookup inTaskS = some (4,
        0)) (hBr : B.rs = rsD ++ rB)
    (hBb : B.bounds = boundsD) (hBa : B.aliases = aliasD ++ ax) (hBi : B.i = A.ret) {res : Nat}
        (hres : 93 ≤ res) {lf : Leaf}
    {σl : List (Nat × Sym)} (hσ : ∀ q ∈ σl, 93 ≤ q.1)
    (hax : ∀ (d2 : MachineData), ∀ q ∈ ax, q.1.eval (B.envAt k (gC σl [(.rax, res)] [] (A.envAt k g st.data) d2) d2) =
      (B.envAt k (gC σl [(.rax, res)] [] (A.envAt k g st.data) d2) d2).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hA : AtO Out cold rt S σs T pool wp cell sc a k tb m0 A X g st)
    (hW : ∀ σ, X g σ st.data → ∀ q, InLim (A.envAt k g st.data) (limS2 A) q → Wr σs σ
        (tb + addrOf inTaskDtpoffLabel) m0 g st.data q)
    (hxo : ∀ σ, PastAt cold rt S σs T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ st1.data → X g σ st.data →
      ExtraOff S m0 (A.envAt k g st.data) σ)
    (hm : Match (A.envAt k g st.data) lf.S st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l A.ret))
    (hrsp : lf.S.reg .rsp = some (.ptr 0 0)) (hpre : ∀ σ, RtPre rt Sr σ st1.data → CallRule st1.data → Pre σ st1.data)
    {n : Nat} (hrdi : (reg st1.data .rdi).toNat = n) (hn : 0 < n) (hal8 : ∀ p, al st1.data p → Al8 (p, n))
    {p : Nat} (hp : B.rs.length ≤ p) (hok : callOk2 σl [(.rax, res)] [] A B p lf.S (limS2 A) [] [] = true)
    (hc : ∀ (d2 : MachineData) q, InLim (A.envAt k g st.data) A.dirty q →
      InLim (B.envAt k (gC σl [(.rax, res)] [] (A.envAt k g st.data) d2) d2) B.dirty q ∨ Out q ∨ Unm m0 q)
    (hX : ∀ σ σ' (st2 : MachineState), E st1.data st2.data → X g σ st.data →
      (g 26 = 0 ∨ FreshK σs σ m0 (g 22, 8 * (g 26).toNat) st.data) →
      PastAt cold rt S σs T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ' st2.data → KeepsB σs m0 σ σ' st.data
          st2.data →
      LiveApart σ' st2.data.dmem → (∀ y ∈ σ.live, y ∈ σ'.live) →
      SameOutside st.data.dmem st2.data.dmem (fun q => InLim (A.envAt k g st.data) (limS2 A) q ∨
        σ.own q ∨ scratch st1.data Sr q ∨ (st1.data.dmem.get? q).isNone) →
      LiveApart σ st1.data.dmem → Kept st.data.dmem st1.data.dmem → rspOf st1.data = Fragment.fragBase m0 →
      (reg st2.data .rax = 0 ∨ (Blk σs m0 (gbOf g) (reg st2.data .rax, n) σ' st2.data ∧ (reg st2.data .rax,
          n) ∉ σ.live)) →
      X' (gC σl [(.rax, res)] [] (A.envAt k g st.data) st2.data) σ' st2.data) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g, AtO Out cold rt S σs T pool wp cell sc a k tb m0 B X' g st2) st1 := by
  have hS8 : 8 ≤ S := by omega
  obtain ⟨⟨hB, -, -, h87⟩, hD, σ, hr, hbuf, hx⟩ := id hA.p
  have hg : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧
      g 56 = tb + addrOf inTaskDtpoffLabel := ⟨hB.2.1, hB.2.2.1, hB.2.2.2.1⟩
  have hB0 : B.rs[0]? = some (17, 2896) := by rw [hBr]; rfl
  have hBl : B.rs[rLcpi0]? = some (87, 16) := by rw [hBr]; rfl
  have hw := writes_of_callOk2 hok
  have hk : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hs1 := hm.sameOutside_within hA.wf hw
  obtain ⟨P1, hD1, hbuf1, hkb1⟩ := writeP h hS8 hr hD hbuf hk hs1 (hW σ hx)
  have hrsp1 := ProverAsm.Commit.X64.Keep.rsp_frag hA (by rw [hAr]; rfl) hm hrsp
  have hpre1 := P1.pre h hSr hrsp1
  have hla1 : LiveApart σ st1.data.dmem := P1.rt.1.2.1
  have he : ∀ {d2 : MachineData}, ∀ j < 93, gC σl [(.rax, res)] [] (A.envAt k g st.data) d2 j = g j :=
    fun {d2} j hj => (gC_gok _ _ _ _ d2 j (by simp [exOf]; omega)).trans (gOf_low hσ _ hj)
  refine (At2.call (B := B) (σ := σl) (res := [(.rax, res)]) (resM := []) (p := p) (lim := limS2 A) (clim := [])
      (cp := [])
      (Rc := fun q => σ.own q ∨ scratch st1.data Sr q ∨ False ∨ (st1.data.dmem.get? q).isNone)
      (H' := fun _ q => Out q ∨ Unm m0 q)
      (P' := PA X' cold rt S σs T pool wp cell sc a k tb (tb + addrOf inTaskDtpoffLabel) m0)
      hA hm hpc (hspec σ) (hpre σ hpre1 (call_rule_frag h hrsp1 (hm.df.trans hB.1))) hBi hok fun st2 hq => ?_).mono fun _ h2 => ⟨_, atP_of h2⟩
  obtain ⟨⟨⟨σ', hpost, hres', hh⟩, hdf2⟩, hE⟩ := hq
  have hkl : ∀ b ∈ σ.live, b ∈ σ'.live := fun b hb => by
    rcases hres' with ⟨-, hl, -⟩ | ⟨-, -, -, hl⟩ <;> rw [hl] <;> simp [hb]
  have hxo1 := hxo σ P1 hx
  refine ⟨callEffP h hSr hO P1 hrsp1 hpost (G' := fun _ => False) (fun _ hq => hq.elim) (fun _ hq => hq)
      (fun _ hq => hq.elim)
      fun r b n hr i hi => ⟨hk _ (hA.wf.mapped r b n hr i hi), (regs_off h hS8 hA hAr hAl hg h87 P1 hxo1 hr hi).1,
        (regs_off h hS8 hA hAr hAl hg h87 P1 hxo1 hr hi).2, id⟩,
    fun c hc => absurd hc List.not_mem_nil, fresh2_none hp, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, ?_⟩
  · rw [hBa] at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact aliasD_at hA hAr hAa hBr (fun j hj => he j (by omega)) ((he 87 (by omega)).trans h87) _ q hq
    · exact hax _ q hq
  · exact boundsD_at h hA hB0 hBl hBb (he 17 (by omega)) ((he 87 (by omega)).trans h87) _ q hq
  · have hq' : InLim (A.envAt k g st.data) A.dirty q := by
      rcases hq with hq | hq
      · rcases inLim_append.mp hq with hq | ⟨t, ht, -⟩
        · exact (inLim_append.mp hq).elim id id
        · exact absurd ht List.not_mem_nil
      · exact hq.elim
    exact (hc st2.data q hq').imp_right fun hx => .inl hx
  · have hnew : ∀ b ∈ σ'.live, b ∉ σ.live → Handed Sr σ σ' (fun _ => False) st1.data st2.data b.1 b.2 := fun b hb
      hnb => by
      rcases hres' with ⟨-, hl, -⟩ | ⟨-, hH, -, hl⟩
      · rw [hl] at hb
        exact absurd hb hnb
      · rw [hl] at hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact hH
        · exact absurd hb hnb
    obtain ⟨P2, hD2, hbuf2, hkb2⟩ := callP h hSr P1 hD1 hbuf1 hrsp1 hpost (G' := fun _ => False) (fun _ hq => hq.elim)
        (fun _ hq => hq)
      (fun _ hq => hq.elim) hpost.2.2.2.2.1 (fun b hb => hkl b (P1.live b hb))
      (fun b hb hnb q hq => by
        obtain ⟨j, hj, rfl⟩ := inRange_eq hq
        exact ((hnew b hb hnb).2.2 j hj).1) hh (hbuf1.imp_right fun hf => hkl _ hf.1)
    have hs2 : SameOutside st.data.dmem st2.data.dmem (fun q => InLim (A.envAt k g st.data) (limS2 A) q ∨
        σ.own q ∨ scratch st1.data Sr q ∨ (st1.data.dmem.get? q).isNone) := fun q hq => by
      rw [hpost.2.2.2.1 q fun hw => hq (.inr (hw.imp_right fun hw => hw.imp_right fun hw => hw.elim
          (fun hg => hg.elim) id)),
        hs1 q fun hw => hq (.inl hw)]
      rfl
    refine hA.p.move (fun j hj => he j (by omega)) (hdf2.trans hB.1.symm) hD2 P2 hbuf2 (hX σ σ' st2 hE hx hbuf P2
        (hkb1.trans hkb2 fun _ h => h)
      P2.rt.1.2.1 hkl hs2 hla1 hk hrsp1 ?_)
    rcases hres' with ⟨h0, -⟩ | ⟨-, hH, hal, hl⟩
    · exact .inl h0
    · rw [hrdi] at hH hl
      have hmem : (reg st2.data .rax, n) ∈ σ'.live := by rw [hl]; exact List.mem_cons_self
      exact .inr ⟨⟨⟨P1.handed h (fun _ hq => hq.elim) hH hmem hn, hn⟩,
          gb_apart_new hbuf1 hkl P2.rt.1.2.1 hmem (handed_new hla1 hH hn),
        hal8 _ hal⟩, handed_new hla1 hH hn⟩

/-- **An allocator's call** (`l`, with the precondition `Pre` and a postcondition `Allocated` of `rdi` bytes), of `n >
0` bytes, returning at `B` (`A.ret`) with the result ghost `res`: null, or a block of `n` bytes handed out along the
fragment, not live before.
-/
theorem allocP (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hSr : Sr + 8 ≤ S)
    (hO : OutOk S σs m0 Out) {l : Label}
    {Pre : RtState → MachineData → Prop} {al : MachineData → BitVec 64 → Prop}
    (hspec : ∀ σ, Spec (Kraken.label! l) (Pre σ) (fun m m' => (∃ σ', Allocated rt Sr σ σ' m m' (reg m' .rax)
        (reg m .rdi).toNat (al m) Host.refuses) ∧
      m'.df = false))
    (hAr : A.rs = rsD ++ rA) (hAl : A.labels = labs1) (hAa : A.aliases.lookup inTaskS = some (4,
        0)) (hBr : B.rs = rsD ++ rB)
    (hBb : B.bounds = boundsD) (hBa : B.aliases = aliasD ++ ax) (hBi : B.i = A.ret) {res : Nat}
        (hres : 93 ≤ res) {lf : Leaf}
    {σl : List (Nat × Sym)} (hσ : ∀ q ∈ σl, 93 ≤ q.1)
    (hax : ∀ (d2 : MachineData), ∀ q ∈ ax, q.1.eval (B.envAt k (gC σl [(.rax, res)] [] (A.envAt k g st.data) d2) d2) =
      (B.envAt k (gC σl [(.rax, res)] [] (A.envAt k g st.data) d2) d2).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hA : AtO Out cold rt S σs T pool wp cell sc a k tb m0 A X g st)
    (hW : ∀ σ, X g σ st.data → ∀ q, InLim (A.envAt k g st.data) (limS2 A) q → Wr σs σ
        (tb + addrOf inTaskDtpoffLabel) m0 g st.data q)
    (hxo : ∀ σ, PastAt cold rt S σs T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ st1.data → X g σ st.data →
      ExtraOff S m0 (A.envAt k g st.data) σ)
    (hm : Match (A.envAt k g st.data) lf.S st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call l A.ret))
    (hrsp : lf.S.reg .rsp = some (.ptr 0 0)) (hpre : ∀ σ, RtPre rt Sr σ st1.data → CallRule st1.data → Pre σ st1.data)
    {n : Nat} (hrdi : (reg st1.data .rdi).toNat = n) (hn : 0 < n) (hal8 : ∀ p, al st1.data p → Al8 (p, n))
    {p : Nat} (hp : B.rs.length ≤ p) (hok : callOk2 σl [(.rax, res)] [] A B p lf.S (limS2 A) [] [] = true)
    (hc : ∀ (d2 : MachineData) q, InLim (A.envAt k g st.data) A.dirty q →
      InLim (B.envAt k (gC σl [(.rax, res)] [] (A.envAt k g st.data) d2) d2) B.dirty q ∨ Out q ∨ Unm m0 q)
    (hX : ∀ σ σ' (st2 : MachineState), X g σ st.data → (g 26 = 0 ∨ FreshK σs σ m0 (g 22, 8 * (g 26).toNat) st.data) →
      PastAt cold rt S σs T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ' st2.data → KeepsB σs m0 σ σ' st.data
          st2.data →
      LiveApart σ' st2.data.dmem → (∀ y ∈ σ.live, y ∈ σ'.live) →
      SameOutside st.data.dmem st2.data.dmem (fun q => InLim (A.envAt k g st.data) (limS2 A) q ∨
        σ.own q ∨ scratch st1.data Sr q ∨ (st1.data.dmem.get? q).isNone) →
      LiveApart σ st1.data.dmem → Kept st.data.dmem st1.data.dmem → rspOf st1.data = Fragment.fragBase m0 →
      (reg st2.data .rax = 0 ∨ (Blk σs m0 (gbOf g) (reg st2.data .rax, n) σ' st2.data ∧ (reg st2.data .rax,
          n) ∉ σ.live)) →
      X' (gC σl [(.rax, res)] [] (A.envAt k g st.data) st2.data) σ' st2.data) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g, AtO Out cold rt S σs T pool wp cell sc a k tb m0 B X' g st2) st1 :=
  allocPR (E := fun _ _ => True) h hSr hO (fun σ m hm => (hspec σ m hm).mono fun _ ⟨h1, h2, h3⟩ => ⟨h1, h2, h3, trivial⟩)
    hAr hAl hAa hBr hBb hBa hBi hres hσ hax hA hW hxo hm hpc hrsp hpre hrdi hn hal8 hp hok hc
    fun σ σ' st2 _ => hX σ σ' st2

/-- **`free` of a block `y`**, returning at `B` (`A.ret`): the runtime takes `y` back, the others stay live. -/
theorem freeP (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0) (hSr : Sr + 8 ≤ S)
    (hO : OutOk S σs m0 Out) (hfree : FreeSpec rt Sr)
    (hAr : A.rs = rsD ++ rA) (hAl : A.labels = labs1) (hAa : A.aliases.lookup inTaskS = some (4,
        0)) (hBr : B.rs = rsD ++ rB)
    (hBb : B.bounds = boundsD) (hBa : B.aliases = aliasD ++ ax) (hBi : B.i = A.ret) {lf : Leaf} {σl : List (Nat × Sym)}
    (hσ : ∀ q ∈ σl, 93 ≤ q.1)
    (hax : ∀ (d2 : MachineData), ∀ q ∈ ax, q.1.eval (B.envAt k (gC σl [] [] (A.envAt k g st.data) d2) d2) =
      (B.envAt k (gC σl [] [] (A.envAt k g st.data) d2) d2).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hA : AtO Out cold rt S σs T pool wp cell sc a k tb m0 A X g st)
    (hW : ∀ σ, X g σ st.data → ∀ q, InLim (A.envAt k g st.data) (limS2 A) q → Wr σs σ
        (tb + addrOf inTaskDtpoffLabel) m0 g st.data q)
    (hxo : ∀ σ, PastAt cold rt S σs T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ st1.data → X g σ st.data →
      ExtraOff S m0 (A.envAt k g st.data) σ)
    (hm : Match (A.envAt k g st.data) lf.S st1.data) (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call "free" A.ret))
    (hrsp : lf.S.reg .rsp = some (.ptr 0 0)) {y : BitVec 64 × Nat} (hrdi : reg st1.data .rdi = y.1)
    (hy : ∀ σ, X g σ st.data → Blk σs m0 (gbOf g) y σ st.data ∧ (g 26 = 0 ∨ y ≠ (g 22, 8 * (g 26).toNat)) ∧
      ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
        ¬ InRange y.1 y.2 (b + BitVec.ofNat 64 i))
    {p : Nat} (hfr : ∀ σ σ' (st2 : MachineState), X g σ st.data → PastAt cold rt S σs T pool wp cell sc a
    (tb + addrOf inTaskDtpoffLabel) m0 σ' st2.data →
      KeepsB σs m0 σ σ' st.data st2.data → σ'.live = σ.live.erase y → Fresh2 m0 st2.data Out B (gC σl [] []
          (A.envAt k g st.data) st2.data) p)
    (hok : callOk2 σl [] [] A B p lf.S (limS2 A) [] [] = true)
    (hc : ∀ (d2 : MachineData) q, InLim (A.envAt k g st.data) A.dirty q →
      InLim (B.envAt k (gC σl [] [] (A.envAt k g st.data) d2) d2) B.dirty q ∨ Out q ∨ Unm m0 q)
    (hX : ∀ σ σ' (st2 : MachineState), X g σ st.data →
      PastAt cold rt S σs T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 σ' st2.data → KeepsB σs m0 σ σ' st.data
          st2.data →
      σ'.live = σ.live.erase y →
      SameOutside st.data.dmem st2.data.dmem (fun q => InLim (A.envAt k g st.data) (limS2 A) q ∨
        σ.own q ∨ scratch st1.data Sr q ∨ InRange y.1 y.2 q ∨ (st1.data.dmem.get? q).isNone) →
      SameOutside st1.data.dmem st2.data.dmem (fun q =>
        σ.own q ∨ scratch st1.data Sr q ∨ InRange y.1 y.2 q ∨ (st1.data.dmem.get? q).isNone) →
      LiveApart σ st1.data.dmem → Kept st.data.dmem st1.data.dmem → rspOf st1.data = Fragment.fragBase m0 →
      X' (gC σl [] [] (A.envAt k g st.data) st2.data) σ' st2.data) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g, AtO Out cold rt S σs T pool wp cell sc a k tb m0 B X' g st2) st1 := by
  have hS8 : 8 ≤ S := by omega
  obtain ⟨⟨hB, -, -, h87⟩, hD, σ, hr, hbuf, hx⟩ := id hA.p
  have hg : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧
      g 56 = tb + addrOf inTaskDtpoffLabel := ⟨hB.2.1, hB.2.2.1, hB.2.2.2.1⟩
  have hB0 : B.rs[0]? = some (17, 2896) := by rw [hBr]; rfl
  have hBl : B.rs[rLcpi0]? = some (87, 16) := by rw [hBr]; rfl
  have hw := writes_of_callOk2 hok
  have hk : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hs1 := hm.sameOutside_within hA.wf hw
  obtain ⟨P1, hD1, hbuf1, hkb1⟩ := writeP h hS8 hr hD hbuf hk hs1 (hW σ hx)
  obtain ⟨hyB, hyg, hyr⟩ := hy σ hx
  have hy1 := hyB.keep hkb1 hyB.1.1.1
  have hrsp1 := ProverAsm.Commit.X64.Keep.rsp_frag hA (by rw [hAr]; rfl) hm hrsp
  have hpre1 := P1.pre h hSr hrsp1
  have hla1 : LiveApart σ st1.data.dmem := P1.rt.1.2.1
  have he : ∀ {d2 : MachineData}, ∀ j < 93, gC σl [] [] (A.envAt k g st.data) d2 j = g j :=
    fun {d2} j hj => (gC_gok _ _ _ _ d2 j (by simp [exOf])).trans (gOf_low hσ _ hj)
  have hPc : FreePre rt Sr σ y.2 st1.data ∧ CallRule st1.data :=
    ⟨⟨hpre1, .inr (hrdi ▸ ⟨hy1.1.1.1, hy1.1.1.2.2.1, hy1.1.1.2.2.2.1,
      fun i hi hs => (fresh_byte h hS8 hy1.1.1 (inR _ hi)).1 (Fragment.callee_scratchRet h.rtPre.1 hSr hrsp1 hs)⟩)⟩,
          call_rule_frag h hrsp1 (hm.df.trans hB.1)⟩
  refine (At2.call (B := B) (σ := σl) (res := []) (resM := []) (p := p) (lim := limS2 A) (clim := []) (cp := [])
      (Rc := fun q => σ.own q ∨ scratch st1.data Sr q ∨ InRange y.1 y.2 q ∨ (st1.data.dmem.get? q).isNone)
      (H' := fun _ q => Out q ∨ Unm m0 q)
      (P' := PA X' cold rt S σs T pool wp cell sc a k tb (tb + addrOf inTaskDtpoffLabel) m0)
      hA hm hpc (hfree σ y.2) hPc hBi hok fun st2 hq => ?_).mono fun _ h2 => ⟨_, atP_of h2⟩
  obtain ⟨⟨σ', hpost, hh⟩, hdf2⟩ := hq
  rcases hpost with ⟨h0, -⟩ | ⟨-, hpost, hlive⟩
  · exact absurd (hrdi ▸ h0) (hla1.2.2 _ hy1.1.1.1).2.2.1
  rw [hrdi] at hpost hlive
  have hxo1 := hxo σ P1 hx
  have src : ∀ q, InRange y.1 y.2 q → σs.own q ∨ Unm m0 q := fun q hq => by
    obtain ⟨j, hj, rfl⟩ := inRange_eq hq
    exact hyB.1.1.2.2.2.2 j hj
  have hkeep : ∀ x ∈ σ.live, x ≠ y → x ∈ σ'.live := fun x hx hne' => by
    rw [hlive]
    exact (List.mem_erase_of_ne hne').mpr hx
  obtain ⟨P2, hD2, hbuf2, hkb2⟩ := callP h hSr P1 hD1 hbuf1 hrsp1 hpost (G' := InRange y.1 y.2) (fun _ hq => .inr hq)
      (fun _ hq => hq)
    (fun q hq => ⟨src q hq, hyB.2.1 q hq⟩) hpost.2.2.2.2.1
    (fun b hb => hkeep b (P1.live b hb) fun e => hyB.1.1.2.1 (e ▸ hb))
    (fun b hb hnb => absurd (List.mem_of_mem_erase (hlive ▸ hb)) hnb) hh
    (hbuf1.elim .inl fun hf => hyg.imp_right fun hne => hkeep _ hf.1 (Ne.symm hne))
  refine ⟨callEffP h hSr hO P1 hrsp1 hpost (G' := InRange y.1 y.2) (fun _ hq => .inr hq) (fun _ hq => hq) src
      fun r b n hr i hi => ⟨hk _ (hA.wf.mapped r b n hr i hi), (regs_off h hS8 hA hAr hAl hg h87 P1 hxo1 hr hi).1,
        (regs_off h hS8 hA hAr hAl hg h87 P1 hxo1 hr hi).2, hyr r b n hr i hi⟩,
    fun c hc => absurd hc List.not_mem_nil, hfr σ σ' st2 hx P2 (hkb1.trans hkb2 fun _ h => h) hlive, fun q hq => ?_,
        fun q hq => ?_, fun q hq => ?_, ?_⟩
  · rw [hBa] at hq
    rcases List.mem_append.mp hq with hq | hq
    · exact aliasD_at hA hAr hAa hBr (fun j hj => he j (by omega)) ((he 87 (by omega)).trans h87) _ q hq
    · exact hax _ q hq
  · exact boundsD_at h hA hB0 hBl hBb (he 17 (by omega)) ((he 87 (by omega)).trans h87) _ q hq
  · have hq' : InLim (A.envAt k g st.data) A.dirty q := by
      rcases hq with hq | hq
      · rcases inLim_append.mp hq with hq | ⟨t, ht, -⟩
        · exact (inLim_append.mp hq).elim id id
        · exact absurd ht List.not_mem_nil
      · exact hq.elim
    exact (hc st2.data q hq').imp_right fun hx => .inl hx
  · have hs2 : SameOutside st.data.dmem st2.data.dmem (fun q => InLim (A.envAt k g st.data) (limS2 A) q ∨
        σ.own q ∨ scratch st1.data Sr q ∨ InRange y.1 y.2 q ∨ (st1.data.dmem.get? q).isNone) := fun q hq => by
      rw [hpost.2.2.2.1 q fun hw => hq (.inr hw), hs1 q fun hw => hq (.inl hw)]
      rfl
    exact hA.p.move (fun j hj => he j (by omega)) (hdf2.trans hB.1.symm) hD2 P2 hbuf2 (hX σ σ' st2 hx P2
        (hkb1.trans hkb2 fun _ h => h)
      hlive hs2 hpost.2.2.2.1 hla1 hk hrsp1)

end

end

end ProverAsm.Layout.X64.Build
