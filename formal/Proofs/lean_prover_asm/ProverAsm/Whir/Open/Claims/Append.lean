module

public import ProverAsm.Whir.Open.Claims.Factors
import all ProverAsm.Whir.Open.Claims.Walks
import ProverAsm.Whir.Open.Blocks.Spec
import ProverAsm.Whir.Open.Ring.Pre
import ProverAsm.Whir.Open.Target.Calls
import ProverAsm.Heavy

/-!
# A claim's products are appended (x86-64)

`go_extend`: `extend_table` for a `Vec` of the frame, with the factors in one of the body's other blocks. `append_gamma`: from directive 2644 to 2651, the products of the blocks' factors to `gamma`.
`append_lanes`: to 2658, those of the lanes' to the lanes' factors. Each comes there or to a refused allocation.
-/

namespace ProverAsm.Whir.Open.Claims

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit ProverAsm.Model.Whir.StackOpen
open ProverX64V3Clmul.Whir.ExtendTable (ExtendSpec)
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)
open ProverAsm.Bus.X64 (wordAt_of_usizeAt)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

set_option linter.unusedSectionVars false
set_option Elab.async false

attribute [local irreducible] claimsAfter openClaims openPowers equalBlocks

@[expose] public section

/-- **Directives 2651 and 2658**: the factors of claim `i` are in the block `b`; the terms are `Te` and the lanes' factors `F`. -/
structure AtPart [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat)
    (e pt pw : BitVec 64 × Nat) (ct cw : Nat) (σ' : RtState) (own : List (BitVec 64 × Nat)) (i : Nat) (b : BitVec 64) (Te : Model.Whir.StackOpen.Terms) (F : List E) (m : MachineData) : Prop where
  built : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own [(b, 32 * a.μ)] Te F (claimWords a pw i) m
  facs : ∀ j (h : j < (facs a i).length), FactorAt m.dmem (off b (32 * j)) (facs a i)[j]
  align : b.toNat % 8 = 0
  rbx : reg m .rbx = b
  r15 : reg m .r15 = a.stackVec

/-- The terms with claim `i`'s products in `gamma`, and not yet its pattern. -/
def midTerms (a : OpenArgs) (i : Nat) : Model.Whir.StackOpen.Terms := { loopTerms a i with gamma := (claimsAfter a (i + 1)).1 }

/-- The lanes' factors with claim `i`'s products, not yet times the claim's power. -/
def rawLanes (a : OpenArgs) (i : Nat) : Array E := extendTable (claimsAfter a i).2.1 (laneF a i)

end

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 m : MachineData} {k i ke : Nat}
  {lines : Nat → BitVec 64 × Nat} {own x : List (BitVec 64 × Nat)} {e pt pw : BitVec 64 × Nat} {ct cw : Nat} {s0 st c : MachineState} {calls : List LibSite} {b : BitVec 64}
  {Te : Model.Whir.StackOpen.Terms} {F : List E} {more : List (Nat × Nat)} {L : List (Nat × Nat)} {R : MachineState → Prop}

local notation "taken" => a.owned ++ a.psBufs.blocks
local notation "Built'" => Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw

theorem ext_mem : ∀ t ∈ ProverX64V3Clmul.Whir.ExtendTable.tables, t ∈ openTables ++ calleeTables := by heavy_decide

theorem ext_tables (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) : RoAt S σ T pool wp tb cell sc taken a.ps m0 (tableRegions ProverX64V3Clmul.Whir.ExtendTable.tables) ∧
    TablesAt m0 S ProverX64V3Clmul.Whir.ExtendTable.tables ∧ (addrOf ".LCPI656_0").toNat % 16 = 0 := by
  have h1 := (Ring.tables_at E.pre).2.1
  refine ⟨(ro_of E.pre E.img).sub fun r hr ↦ ?_, fun t ht ↦ h1 t (ext_mem t ht), (h1 (".LCPI656_0", shuffleA) (List.mem_append_left _ (by decide +kernel))).1.2⟩
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨t, ext_mem t ht, rfl⟩))

theorem ext_label : ProverX64V3Clmul.Whir.BasisExtendTable.entryLabel ∈ (((callsIn code 0 code.length).filterMap (·.2)).filter fun l ↦ l ∉ stopEntries ∧ '@' ∉ l.toList).dedup :=
  callee_of_site 2650 (by decide +kernel) (by decide +kernel)

/-- A factor in a block that stays. -/
theorem facs_same {bs : List (BitVec 64 × Nat)} {d d' : DataMem} (h : OwnSame bs d d') {b : BitVec 64 × Nat} (hb : b ∈ bs) {o : Nat} (ho : o + 32 ≤ b.2) {f : Factor} (hf : FactorAt d (off b.1 o) f) : FactorAt d' (off b.1 o) f :=
  factorAt_keep (fun t ht ↦ by
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h b hb _ (inRange_lt' (by omega))) hf

/-- **`extend_table`** of the `Vec` at the frame's offset `o`, with the factors at the offset `q` of the block `b` of `x`. `L`: the frame's ranges that the code before the call wrote since the state `m`. -/
theorem go_extend {o q : Nat} {b : BitVec 64 × Nat} {out : List E} {fs : List Factor} (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hx : ExtendSpec ke rt Sr) (hSr : Sr + (openFrame + 8) ≤ S)
    (ho : o + 24 + 48 ≤ openFrame) (B : Built' σ' own x Te F more m)
    (hc : CallKept rt S σ T pool wp tb cell sc (openFrame + 8) taken a.ps m0 σ' lines own c.data ∧ Same m0 a.ps L own m.dmem c.data.dmem) (hcl : clear L o 24 = true)
    (hv : VecEOf m.dmem (ofr m0 o) out) (hold : ∀ b ∈ vecBlock m.dmem (ofr m0 o) 24, b ∈ own ∧ b ∉ x) (hb : b ∈ x) (hk : q + 32 * fs.length ≤ b.2)
    (hfs : ∀ i (hi : i < fs.length), FactorAt m.dmem (off b.1 (q + 32 * i)) fs[i]) (hlen : fs.length < 64) (hfew : out.length + 2 ^ fs.length ≤ 2 ^ 51)
    (hpc : c.pc = Kraken.label! ProverX64V3Clmul.Whir.BasisExtendTable.entryLabel) (hdi : reg c.data .rdi = ofr m0 o) (hsi : reg c.data .rsi = off b.1 q) (hdx : reg c.data .rdx = BitVec.ofNat 64 fs.length)
    (hr : Reaches s0 c)
    (cont : ∀ r σ'' own', r.pc = retOf c.data → (∀ g, calleeSaved g = true → reg r.data g = reg c.data g) → Reaches s0 r → CallKept rt S σ T pool wp tb cell sc openFrame taken a.ps m0 σ'' lines own' r.data →
      Same m0 a.ps (L ++ [(o, o + 24)]) (own.filter (· ∉ vecBlock m.dmem (ofr m0 o) 24)) m.dmem r.data.dmem → FrSame m0 openFrame (openFrame + 24) [(o, o + 24)] c.data.dmem r.data.dmem → Swaps own own' x x (vecBlock m.dmem (ofr m0 o) 24) (vecBlock r.data.dmem (ofr m0 o) 24) →
      VecEOf r.data.dmem (ofr m0 o) (extendTable out.toArray fs).toList → Eventually (step1 Host.exe) R r)
    (stop : ∀ z, StageStop (openStage k calls) s0 z → R z) : Eventually (step1 Host.exe) R c := by
  have hF : openFrame = 18056 := rfl
  obtain ⟨hk1, hs1⟩ := hc
  obtain ⟨t1, t2, t3⟩ := ext_tables E
  have hxo : ∀ b ∈ x, b ∈ own := fun b hb ↦ B.mid.held b (List.mem_append_left _ hb)
  have he : Eqs m.dmem c.data.dmem (ofr m0 o) 24 := Eqs.ofFrame hs1.frame hcl (by omega)
  have hbe := vecBlock_same he 24
  have hv' := hv.keep he (hs1.held.sub fun b hb ↦ (hold b hb).1)
  obtain ⟨p, hv'⟩ := hv'
  have hold' : ∀ b ∈ vecBlock c.data.dmem (ofr m0 o) 24, b ∈ own := fun b hb ↦ (hold b (hbe ▸ hb)).1
  have hl := slot_lent E.home hk1 (by omega) hSr (o := o) (k := 24) ho
  have hoff : ∀ b ∈ own, ∀ q, InRange b.1 b.2 q → ¬ InRange (ofr m0 o) 24 q := fun b hb q h1 h2 ↦ hk1.own_stk E.home hb h1 (hl.2 q h2)
  refine extend_step (L := [(o, o + 24)]) (v := ofr m0 o) (o := q) E.home E.args hx t1 t2 t3 hSr (by omega) (by decide) hk1 hpc hdi hsi hdx hv' hold' (spot_slot E.home E.args hk1 (by omega) hSr hold' ho) (hxo b hb)
    (fun h ↦ (hold b (hbe ▸ h)).2 hb) (fun q h1 h2 ↦ hoff b (hxo b hb) q h2 h1) hk (fun i hi ↦ ?_) hlen hfew hr (fun r σ2 new hpc2 _ hst hr2 hk2 hn hfr hv2 ↦ ?_)
    fun z hz ha ↦ stop z (.sub (d := SubSite.place _ ProverX64V3Clmul.Runtime.AllocAbort) (by rw [Target.open_subs]; exact Target.stage_sub ext_label) hr hpc ⟨hz, ha⟩)
  · rw [off_off]
    exact facs_same hs1.held (hxo b hb) (by omega) (hfs i hi)
  subst hn
  rw [hbe] at hk2 hfr hst
  refine cont r σ2 _ hpc2 hst.saved hr2 hk2 ⟨hs1.frame.trans hst.fr, fun b hb q hq ↦ ?_, fun q hq ↦ (hst.ps q hq).trans (hs1.state q hq)⟩ hst.fr ⟨fun b hb hn ↦ ?_, fun b hb ↦ ?_, ?_, fun b hb ↦ ?_⟩ hv2
  · obtain ⟨h1, h2⟩ := List.mem_filter.mp hb
    exact (hst.own b h1 (of_decide_eq_true h2) q hq (hoff b h1 q hq)).trans (hs1.held b h1 q hq)
  · exact mem_swapped.mpr (.inr ⟨hb, fun h ↦ hn (List.mem_append_right _ h)⟩)
  · exact (List.mem_append.mp hb).elim (fun hb ↦ mem_swapped.mpr (.inr ⟨hxo b hb, fun h ↦ (hold b h).2 hb⟩)) fun hb ↦ mem_swapped.mpr (.inl hb)
  · have h1 : (vecBlock r.data.dmem (ofr m0 o) 24).Nodup := by unfold vecBlock; split <;> simp
    exact List.nodup_append.mpr ⟨(List.nodup_append.mp B.busy_nodup).1, h1, fun b hb b' hb' he ↦ by
      subst he
      exact (hfr b hb').elim (fun h ↦ h (hxo b hb)) fun h ↦ (hold b h).2 hb⟩
  · exact (List.mem_append.mp hb).elim (fun hb ↦ .inl (List.mem_append_left _ hb)) fun hb ↦ (hfr b hb).symm.imp_left (List.mem_append_right _)

/-- The factors of the blocks and of the lanes, among all. -/
theorem midF_get (h : 16 ≤ a.μ) {j : Nat} (hj : j < (midF a i).length) : ∃ h' : 10 + j < (facs a i).length, (midF a i)[j] = (facs a i)[10 + j] := by
  rw [midF_length h] at hj
  refine ⟨by rw [facs_length]; unfold openLane at hj; omega, ?_⟩
  simp only [midF, List.getElem_take, List.getElem_drop]

theorem laneF_get (h : 16 ≤ a.μ) {j : Nat} (hj : j < (laneF a i).length) : ∃ h' : openLane a + j < (facs a i).length, (laneF a i)[j] = (facs a i)[openLane a + j] := by
  rw [laneF_length h] at hj
  have hl : openLane a = a.μ - 6 := rfl
  refine ⟨by rw [facs_length]; omega, ?_⟩
  simp only [laneF, List.getElem_drop]
  congr 1
  omega

/-- **The products of the blocks' factors**, from directive 2644 to 2651. -/
theorem append_gamma (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hx : ExtendSpec ke rt Sr) (hSr : Sr + (openFrame + 8) ≤ S) (hn : a.rest.length + 1 ≤ maxStackedClaims) (hi : i < a.rest.length)
    (h : AtFacs rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own i b st.data) (hpc : st.pc = Host.addrOf (k + 2644)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ StageStop (openStage k calls) s0 z ∨ (Reaches s0 z ∧ z.pc = Host.addrOf (k + 2651) ∧ ∃ σ2 own2,
      AtPart rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ2 own2 i b (midTerms a i) (claimsAfter a i).2.1.toList z.data)) st := by
  have hF : openFrame = 18056 := rfl
  have hm : maxStackedClaims = 512 := rfl
  have hl : openLane a = a.μ - 6 := rfl
  obtain ⟨b1, b2, -⟩ := Blocks.stack_facts E.pre
  have B := h.built
  have hsz := (after_sizes (a := a) b1 (Nat.le_of_lt hi)).gamma
  have hml := midF_length (i := i) b1
  let g := ghosts m0 openFrame [b, a.stackVec, BitVec.ofNat 64 320, BitVec.ofNat 64 (openLane a - 10)]
  have hrs : tX.regions g = frameReg m0 openFrame 16 :: [] := rfl
  refine built_go E B [] (fun _ hb ↦ (nomatch hb)) wX hrs trivial .nil hpc rfl ⟨h.rbx, h.r15, trivial⟩
    ⟨word_in (n := 16) (B.word (o := 56) (v := 320) (by simp [claimWords, loopWords])) rfl, word_in (n := 16) (B.word (o := 64) (v := openLane a - 10) (by simp [claimWords, loopWords])) (natW (by omega)), trivial⟩
    trivial trivial trivial trivial ⟨rfl, trivial⟩ hr ⟨fun z hl hz hK ↦ ?_, trivial⟩
  have hc := leaf_call hK [(0, 0, 8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hp2 : 2 ^ (openLane a - 10) ≤ 2 ^ 20 := Nat.pow_le_pow_right (by decide) (by omega)
  refine go_extend (calls := calls) (o := 5248) (q := 320) (b := (b, 32 * a.μ)) (fs := midF a i) (out := (claimsAfter a i).1.toList) E hx hSr (by omega) B hc (by decide +kernel) B.terms.1 (fun b hb ↦ B.held (List.mem_append_left _ (mem_termsBlocks.mpr (.inl hb))))
    List.mem_cons_self (by rw [hml]; simp only; omega) (fun j hj ↦ ?_) (by omega) (by rw [hml, Array.length_toList, hsz]; have := Nat.mul_le_mul (show i ≤ 511 by omega) hp2; omega) hl.2.2.1
    (go_reg hl .rdi (.ptr 0 5256) (by decide +kernel) (Blocks.ofr_ptr 5248)) (go_reg hl .rsi (.bin .add .W64 (.var 18) (.var 20)) (by decide +kernel) (addW _ _))
    (by rw [hml]; exact go_reg hl .rdx (.var 21) (by decide +kernel) rfl) hz (fun r σ2 own2 hpc2 hsv hr2 hk2 hs2 _ hw2 hv2 ↦ .done _ (.inr ⟨hr2, hpc2.trans hl.2.2.2, σ2, own2, ?_, fun j hj ↦ ?_, h.align, ?_, ?_⟩)) fun z hz ↦ .inl hz
  · obtain ⟨h', e1⟩ := midF_get b1 hj
    rw [e1, show 320 + 32 * j = 32 * (10 + j) by omega]
    exact h.facs _ h'
  · refine B.set_gamma hk2 (hs2.weaken (L' := [(0, 0), (5248, 5272)]) (fun b hb ↦ ?_) (by decide +kernel)) (by decide +kernel) hw2 ?_ (hs2.words rfl fun w hw ↦ B.mid.more w hw)
    · obtain ⟨h1, h2⟩ := List.mem_filter.mp hb
      exact List.mem_filter.mpr ⟨h1, decide_eq_true fun hx ↦ of_decide_eq_true h2 (List.mem_append_right _ hx)⟩
    · rw [claimsAfter_succ hi]; exact hv2
  · refine facs_same (b := (b, 32 * a.μ)) hs2.held (List.mem_filter.mpr ⟨B.mid.held _ (List.mem_append_left _ List.mem_cons_self), decide_eq_true fun hx ↦ ?_⟩) (by rw [facs_length] at hj; simp only; omega) (h.facs j hj)
    exact (B.held (List.mem_append_left _ (mem_termsBlocks.mpr (.inl hx)))).2 List.mem_cons_self
  · exact (hsv .rbx rfl).trans (go_reg hl .rbx (.var 18) (by decide +kernel) rfl)
  · exact (hsv .r15 rfl).trans (go_reg hl .r15 (.var 19) (by decide +kernel) rfl)

/-- **The products of the lanes' factors**, from directive 2651 to 2658. -/
theorem append_lanes (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hx : ExtendSpec ke rt Sr) (hSr : Sr + (openFrame + 8) ≤ S) (hn : a.rest.length + 1 ≤ maxStackedClaims) (hi : i < a.rest.length)
    (h : AtPart rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own i b (midTerms a i) (claimsAfter a i).2.1.toList st.data) (hpc : st.pc = Host.addrOf (k + 2651)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ StageStop (openStage k calls) s0 z ∨ (Reaches s0 z ∧ z.pc = Host.addrOf (k + 2658) ∧ ∃ σ2 own2,
      AtPart rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ2 own2 i b (midTerms a i) (rawLanes a i).toList z.data ∧ reg z.data .r12 = BitVec.ofNat 64 (claimsAfter a i).2.1.size ∧ reg z.data .rbp = BitVec.ofNat 64 10)) st := by
  have hF : openFrame = 18056 := rfl
  have hm : maxStackedClaims = 512 := rfl
  have hl : openLane a = a.μ - 6 := rfl
  obtain ⟨b1, b2, -⟩ := Blocks.stack_facts E.pre
  have B := h.built
  have hsz := (after_sizes (a := a) b1 (Nat.le_of_lt hi)).lanes
  have hml := laneF_length (i := i) b1
  obtain ⟨lp, hv⟩ := id B.lanes
  have w2 := wordAt_of_usizeAt hv.2.2.1
  rw [ofr_off, Array.length_toList] at w2
  let g := ghosts m0 openFrame [b, a.stackVec, BitVec.ofNat 64 10, BitVec.ofNat 64 (32 * openLane a), BitVec.ofNat 64 (claimsAfter a i).2.1.size, BitVec.ofNat 64 6]
  have hrs : tY.regions g = frameReg m0 openFrame 16 :: [] := rfl
  refine built_go E B [] (fun _ hb ↦ (nomatch hb)) wY hrs trivial .nil hpc rfl ⟨h.rbx, h.r15, trivial⟩
    ⟨word_in (n := 16) (B.word (o := 96) (v := 10) (by simp [claimWords, loopWords, varWords, show lowVarsMax = 10 from rfl])) rfl, word_in (n := 16) (B.word (o := 152) (v := 32 * openLane a) (by simp [claimWords, loopWords])) (natW (by omega)),
      word_in (n := 16) (o := 11880) w2 (natW (by omega)), word_in (n := 16) (B.word (o := 88) (v := 6) (by simp [claimWords, loopWords])) rfl, trivial⟩
    trivial trivial trivial trivial ⟨rfl, trivial⟩ hr ⟨fun z hl hz hK ↦ ?_, trivial⟩
  have hc := leaf_call hK [(0, 0, 8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hold : ∀ b' ∈ vecBlock st.data.dmem (ofr m0 11864) 24, b' ∈ own ∧ b' ∉ [(b, 32 * a.μ)] := fun b hb ↦ B.held (List.mem_append_right _ hb)
  refine go_extend (calls := calls) (o := 11864) (q := 32 * openLane a) (b := (b, 32 * a.μ)) (fs := laneF a i) (out := (claimsAfter a i).2.1.toList) E hx hSr (by omega) B hc (by decide +kernel) B.lanes hold
    List.mem_cons_self (by rw [hml]; simp only; omega) (fun j hj ↦ ?_) (by omega) (by rw [hml, Array.length_toList, hsz]; omega) hl.2.2.1
    (go_reg hl .rdi (.ptr 0 11872) (by decide +kernel) (Blocks.ofr_ptr 11864)) (go_reg hl .rsi (.bin .add .W64 (.var 18) (.var 21)) (by decide +kernel) (addW _ _))
    (by rw [hml]; exact go_reg hl .rdx (.var 23) (by decide +kernel) rfl) hz (fun r σ2 own2 hpc2 hsv hr2 hk2 hs2 _ hw2 hv2 ↦ .done _ (.inr ⟨hr2, hpc2.trans hl.2.2.2, σ2, own2, ⟨?_, fun j hj ↦ ?_, h.align, ?_, ?_⟩, ?_, ?_⟩)) fun z hz ↦ .inl hz
  · obtain ⟨h', e1⟩ := laneF_get b1 hj
    rw [e1, show 32 * openLane a + 32 * j = 32 * (openLane a + j) by omega]
    exact h.facs _ h'
  · refine B.set_lanes hk2 (hs2.weaken (L' := [(0, 0), (11864, 11888)]) (fun b hb ↦ ?_) (by decide +kernel)) (by decide +kernel) (by decide +kernel) hw2 hv2 (hs2.words rfl fun w hw ↦ B.mid.more w hw)
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hb
    exact List.mem_filter.mpr ⟨h1, decide_eq_true fun hx ↦ of_decide_eq_true h2 (List.mem_append_right _ hx)⟩
  · exact facs_same (b := (b, 32 * a.μ)) hs2.held (List.mem_filter.mpr ⟨B.mid.held _ (List.mem_append_left _ List.mem_cons_self), decide_eq_true fun hx ↦ (hold _ hx).2 List.mem_cons_self⟩) (by rw [facs_length] at hj; simp only; omega) (h.facs j hj)
  · exact (hsv .rbx rfl).trans (go_reg hl .rbx (.var 18) (by decide +kernel) rfl)
  · exact (hsv .r15 rfl).trans (go_reg hl .r15 (.var 19) (by decide +kernel) rfl)
  · exact (hsv .r12 rfl).trans (go_reg hl .r12 (.var 22) (by decide +kernel) rfl)
  · exact (hsv .rbp rfl).trans (go_reg hl .rbp (.var 20) (by decide +kernel) rfl)

end

#guard_axioms append_gamma
#guard_axioms append_lanes

end ProverAsm.Whir.Open.Claims
