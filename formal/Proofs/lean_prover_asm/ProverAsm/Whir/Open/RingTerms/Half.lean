module

public import ProverAsm.Whir.Open.RingTerms.Low
public import ProverAsm.Whir.Open.RingTerms.Fold
public import ProverAsm.Whir.Open.RingTerms.Tables
import all ProverAsm.Whir.Open.RingTerms.Walks
import ProverAsm.Whir.Open.Claims.NewBlocks
import ProverAsm.Whir.Open.Blocks.Spec
import ProverAsm.Heavy

/-!
# The ring's `BitFold` and the blocks' factors (x86-64)

`fold_made`: from directive 3287 to 3294, the `BitFold` of the low factors' table is at 10280 (`AtHalf`). `high_table`: to 3302, the table of the blocks' factors is there too (`AtHigh`). Each ends at a refused allocation or there.
-/

namespace ProverAsm.Whir.Open.RingTerms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit ProverAsm.Model.Whir.StackOpen
open ProverX64V3Clmul.Whir.ExtendTable (ExtendSpec)
open ProverAsm.Whir.Open.Claims (go_reg go_word facs_same bytes_keep)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

set_option linter.unusedSectionVars false
set_option Elab.async false

attribute [local irreducible] openClaims openPowers equalBlocks activeTerms

@[expose] public section

/-- The factors of the blocks of a lane, and their table. -/
def ringMid (a : OpenArgs) : List Factor := ((ringFacs a).drop 10).take (openLane a - 10)
def highTable (a : OpenArgs) : Array E := extendTable #[] (ringMid a)

/-- The words of the `BitFold` at 10280: its tables at `t`, its nibbles at `N`. -/
def foldWords (t N : BitVec 64) : List (Nat × Nat) := [(10280, 128), (10288, t.toNat), (10296, 128), (10304, 3072), (10312, N.toNat), (10320, 3072), (10328, 128)]

/-- The words from 3287 on: the low factors' table is at `tp`, with room for `cap`. -/
def halfWords (a : OpenArgs) (e pt : BitVec 64 × Nat) (b tp t N : BitVec 64) (cap : Nat) : List (Nat × Nat) := (56, cap) :: (152, tp.toNat) :: (foldWords t N ++ factorWords a e pt b)

/-- **The `BitFold`'s bytes**: the byte tables of the low weights at `t`, the nibble tables at `N`. -/
structure FoldBytes (a : OpenArgs) (t N : BitVec 64) (d : DataMem) : Prop where
  look : BytesAt d t ((lookupTables (lowWeights a)).flatMap E.toBytes)
  nib : BytesAt d N (nibbleTables (lowWeights a))
  align : t.toNat % 8 = 0

/-- **Directive 3294**: the `BitFold` is at 10280. -/
structure AtHalf [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat)
    (e pt pw : BitVec 64 × Nat) (ct cw : Nat) (σ' : RtState) (own : List (BitVec 64 × Nat)) (b tp t N : BitVec 64) (cap : Nat) (m : MachineData) : Prop where
  built : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own [(N, 196608), (t, 795648), (tp, 24 * cap), (b, 32 * a.μ)] (activeTerms a) (openClaims a).2.1.toList (halfWords a e pt b tp t N cap) m
  room : 1024 ≤ cap ∧ cap < 2 ^ 63
  fold : FoldBytes a t N m.dmem
  facs : ∀ l (h : l < (ringFacs a).length), FactorAt m.dmem (off b (32 * l)) (ringFacs a)[l]
  rbp : reg m .rbp = BitVec.ofNat 64 a.point.length
  rbx : reg m .rbx = BitVec.ofNat 64 320

/-- **Directive 3302**: the table of the blocks' factors is at `hp`, with room for `hcap`, its `Vec` at 640. -/
structure AtHigh [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat)
    (e pt pw : BitVec 64 × Nat) (ct cw : Nat) (σ' : RtState) (own : List (BitVec 64 × Nat)) (b tp t N hp : BitVec 64) (cap hcap : Nat) (m : MachineData) : Prop where
  built : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own [(hp, 24 * hcap), (N, 196608), (t, 795648), (tp, 24 * cap), (b, 32 * a.μ)] (activeTerms a) (openClaims a).2.1.toList
    ((640, hcap) :: (648, hp.toNat) :: (656, 2 ^ (openLane a - 10)) :: halfWords a e pt b tp t N cap) m
  room : 1024 ≤ cap ∧ cap < 2 ^ 63
  highs : 2 ^ (openLane a - 10) ≤ hcap ∧ hcap < 2 ^ 63
  fold : FoldBytes a t N m.dmem
  high : VecOfAt m.dmem (ofr m0 640) hp 24 8 (EAt m.dmem) (highTable a).toList
  facs : ∀ l (h : l < (ringFacs a).length), FactorAt m.dmem (off b (32 * l)) (ringFacs a)[l]
  rbp : reg m .rbp = BitVec.ofNat 64 a.point.length

end

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 m : MachineData} {k ke kb cap : Nat}
  {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {e pt pw : BitVec 64 × Nat} {ct cw : Nat} {s0 st : MachineState} {calls : List LibSite} {b tp t N : BitVec 64}

theorem ringMid_length (h : 16 ≤ a.μ) : (ringMid a).length = openLane a - 10 := by rw [ringMid, List.length_take, List.length_drop, ringFacs_length]; unfold openLane; omega

theorem ringMid_get (h : 16 ≤ a.μ) {j : Nat} (hj : j < (ringMid a).length) : ∃ h' : 10 + j < (ringFacs a).length, (ringMid a)[j] = (ringFacs a)[10 + j] := by
  rw [ringMid_length h] at hj
  refine ⟨by rw [ringFacs_length]; unfold openLane at hj; omega, ?_⟩
  simp only [ringMid, List.getElem_take, List.getElem_drop]

theorem lowWeights_size (h : 16 ≤ a.μ) : (lowWeights a).size = 1024 := table_size (ringLow_length h)
theorem highTable_size (h : 16 ≤ a.μ) : (highTable a).size = 2 ^ (openLane a - 10) := table_size (ringMid_length h)

theorem FoldBytes.keep {d d' : DataMem} {bs : List (BitVec 64 × Nat)} (hm : 16 ≤ a.μ) (h : FoldBytes a t N d) (hs : OwnSame bs d d') (h1 : (t, 795648) ∈ bs) (h2 : (N, 196608) ∈ bs) : FoldBytes a t N d' :=
  ⟨bytes_keep hs h1 (by rw [lookupTables_length, lowWeights_size hm]) h.look, bytes_keep hs h2 (by rw [nibbleTables_length, lowWeights_size hm]) h.nib, h.align⟩

/-- **The ring's `BitFold`**, from directive 3287 to 3294. -/
theorem fold_made (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hp : Placed ProverX64V3Clmul.Field.BitFoldNew.code kb) (hmal : MallocSpec rt Sr) (hset : MemsetSpec rt Sr) (hcpy : MemcpySpec rt Sr)
    (hSr : ProverX64V3Clmul.BitFold.newStack Sr + (openFrame + 8) ≤ S) (h : AtLow rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own b tp cap st.data)
    (hpc : st.pc = Host.addrOf (k + 3287)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ StageStop (openStage k calls) s0 z ∨ (Reaches s0 z ∧ z.pc = Host.addrOf (k + 3294) ∧ ∃ σ2 own2 t N, AtHalf rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ2 own2 b tp t N cap z.data)) st := by
  have hF : openFrame = 18056 := rfl
  have b1 := (Blocks.stack_facts E.pre).1
  have hsz := lowWeights_size b1
  have hlen : (lowWeights a).toList.length = 1024 := by rw [Array.length_toList, hsz]
  have B := h.built
  have hro := h.room
  have hxo : ∀ c ∈ [(tp, 24 * cap), (b, 32 * a.μ)], c ∈ own := fun c hc ↦ B.mid.held _ (List.mem_append_left _ hc)
  have hto : (tp, 24 * cap) ∈ own := hxo _ List.mem_cons_self
  have hbo : (b, 32 * a.μ) ∈ own := hxo _ (List.mem_cons_of_mem _ List.mem_cons_self)
  let g := ghosts m0 openFrame [BitVec.ofNat 64 cap, tp, BitVec.ofNat 64 1024]
  have hrs : rD.regions g = frameReg m0 openFrame 16 :: [] := rfl
  refine built_go E B [] (fun _ hb ↦ (nomatch hb)) yD hrs trivial .nil hpc rfl trivial
    ⟨word_in (n := 16) (B.word (o := 640) (v := cap) List.mem_cons_self) (natW (by omega)), word_in (n := 16) (B.word (o := 648) (v := tp.toNat) (List.mem_of_getElem? (i := 1) rfl)) rfl, word_in (n := 16) (B.word (o := 656) (v := 1024) (List.mem_of_getElem? (i := 2) rfl)) rfl, trivial⟩
    trivial trivial trivial trivial ⟨rfl, trivial⟩ hr ⟨fun c hl hz hK ↦ ?_, trivial⟩
  have hc := leaf_call hK [(0, 0, 8), (0, 160, 168), (0, 64, 72)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨-, -, -, -, -, v6, v7⟩ := h.table
  have hws : EsAt c.data.dmem tp (lowWeights a).toList := by
    have h1 : EsAt st.data.dmem tp (lowWeights a).toList := ⟨v6, esBytes_of v7⟩
    exact Eqs.es (fun i hi ↦ hc.2.held _ hto _ (inRange_lt' (by rw [hlen] at hi; simp only; omega))) h1
  have hdiv : (lowWeights a).toList.length / 8 = 128 := by rw [hlen]
  refine go_fold (calls := calls) (o := 10280) (b := (tp, 24 * cap)) (ws := (lowWeights a).toList) (more' := factorWords a e pt b) E hp hmal hset hcpy hSr (by omega) B hc (by decide +kernel) rfl
    (fun _ h ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))) hto (by rw [hlen]; simp only; omega) hws (by rw [hlen]; decide) hl.2.2.1 (go_reg hl .rdi (.ptr 0 10288) (by decide +kernel) (Blocks.ofr_ptr 10280))
    (go_reg hl .rsi (.var 19) (by decide +kernel) rfl) (by rw [go_reg hl .rdx (.var 20) (by decide +kernel) rfl, hlen]; rfl) hz (fun r σ2 t N hpc2 hsv hr2 hs2 hs3 hta hw2 ht hn B2 ↦ ?_) fun z hz ↦ .inl hz
  rw [hdiv] at hw2 ht hn B2
  rw [Array.toArray_toList] at ht hn
  obtain ⟨w0, w1, w2, w3, w4, w5, w6⟩ := hw2
  rw [ofr_off] at w1 w2 w3 w4 w5 w6
  have w56 := hs3.word (o := 56) (by decide) (by decide) (go_word hrs hl 56 (.var 18) (n := cap) (by decide +kernel) (natW (by omega)))
  have w152 := hs3.word (o := 152) (by decide) (by decide) (go_word hrs hl 152 (.var 19) (n := tp.toNat) (by decide +kernel) rfl)
  have W := fun {o v : Nat} (h : UsizeAt r.data.dmem (ofr m0 o) v) ↦ ProverAsm.Bus.X64.wordAt_of_usizeAt h
  refine .done _ (.inr ⟨hr2, hpc2.trans hl.2.2.2, σ2, _, t, N, ⟨((((((((B2.add (W w6)).add (W w5)).add (W w4)).add (W w3)).add (W w2)).add (W w1)).add (W w0)).add w152).add w56, hro, ⟨lookup_at ?_, nibble_at ?_, hta⟩,
    fun l hl' ↦ facs_same (b := (b, 32 * a.μ)) hs2.held hbo (by rw [ringFacs_length] at hl'; simp only; omega) (h.facs l hl'), (hsv .rbp rfl).trans (go_reg hl .rbp (.reg .rbp) (by decide +kernel) h.rbp), (hsv .rbx rfl).trans (go_reg hl .rbx (.reg .rbx) (by decide +kernel) h.rbx)⟩⟩)
  · rw [hsz]; exact ht
  · rw [hsz]; exact hn

/-- **The table of the blocks' factors**, from directive 3294 to 3302. -/
theorem high_table (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hx : ExtendSpec ke rt Sr) (hSr : Sr + (openFrame + 8) ≤ S) (h : AtHalf rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own b tp t N cap st.data)
    (hpc : st.pc = Host.addrOf (k + 3294)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ StageStop (openStage k calls) s0 z ∨ (Reaches s0 z ∧ z.pc = Host.addrOf (k + 3302) ∧ ∃ σ2 own2 hp hcap, AtHigh rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ2 own2 b tp t N hp cap hcap z.data)) st := by
  have hF : openFrame = 18056 := rfl
  obtain ⟨b1, b2, -⟩ := Blocks.stack_facts E.pre
  have hlen := ringMid_length b1
  have hl6 : openLane a = a.μ - 6 := rfl
  have B := h.built
  have hxo : ∀ c ∈ [(N, 196608), (t, 795648), (tp, 24 * cap), (b, 32 * a.μ)], c ∈ own := fun c hc ↦ B.mid.held _ (List.mem_append_left _ hc)
  have hbm : (b, 32 * a.μ) ∈ [(N, 196608), (t, 795648), (tp, 24 * cap), (b, 32 * a.μ)] := by simp
  have W := fun {o v : Nat} (h : (o, v) ∈ factorWords a e pt b) ↦ B.word (o := o) (v := v) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ h)))
  let g := ghosts m0 openFrame [b, BitVec.ofNat 64 (openLane a - 10)]
  have hrs : rF.regions g = frameReg m0 openFrame 16 :: [] := rfl
  refine built_go E B [] (fun _ hb ↦ (nomatch hb)) yF hrs trivial .nil hpc rfl ⟨h.rbx, trivial⟩
    ⟨word_in (n := 16) (W (o := 32) (v := b.toNat) List.mem_cons_self) rfl, word_in (n := 16) (W (o := 64) (v := openLane a - 10) (List.mem_of_getElem? (i := 13) rfl)) (natW (by omega)), trivial⟩
    trivial trivial trivial trivial ⟨rfl, trivial⟩ hr ⟨fun c hl hz hK ↦ ?_, trivial⟩
  have hc := leaf_call hK [(0, 0, 8), (0, 648, 672)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hfs : ∀ j (hj : j < (ringMid a).length), FactorAt st.data.dmem (off b (320 + 32 * j)) (ringMid a)[j] := fun j hj ↦ by
    obtain ⟨h', e1⟩ := ringMid_get b1 hj
    rw [e1, show 320 + 32 * j = 32 * (10 + j) by omega]
    exact h.facs _ h'
  refine go_table (calls := calls) (o := 640) (q := 320) (b := (b, 32 * a.μ)) (fs := ringMid a) (more' := halfWords a e pt b tp t N cap) E hx hSr (by omega) B hc (by decide +kernel) rfl (fun _ h ↦ h) hbm (by rw [hlen]; simp only; omega) hfs (by omega)
    (go_word hrs hl 640 (.lit 0) (n := 0) (by decide +kernel) rfl) (go_word hrs hl 648 (.lit 8) (n := 8) (by decide +kernel) rfl) (go_word hrs hl 656 (.lit 0) (n := 0) (by decide +kernel) rfl) hl.2.2.1
    (go_reg hl .rdi (.ptr 0 648) (by decide +kernel) (Blocks.ofr_ptr 640)) (go_reg hl .rsi (.bin .add .W64 (.var 18) (.lit 320)) (by decide +kernel) (addW _ _)) (by rw [hlen]; exact go_reg hl .rdx (.var 19) (by decide +kernel) rfl) hz
    (fun r σ2 own2 hp hcap hpc2 hsv hr2 hs2 _ h1 h2 hv B2 ↦ .done _ (.inr ⟨hr2, hpc2.trans hl.2.2.2, σ2, own2, hp, hcap, ?_⟩)) fun z hz ↦ .inl hz
  rw [hlen] at h1 B2
  exact ⟨B2, h.room, ⟨h1, h2⟩, h.fold.keep b1 hs2.held (hxo _ (by simp)) (hxo _ (by simp)), hv, fun l hl' ↦ facs_same (b := (b, 32 * a.μ)) hs2.held (hxo _ hbm) (by rw [ringFacs_length] at hl'; simp only; omega) (h.facs l hl'),
    (hsv .rbp rfl).trans (go_reg hl .rbp (.reg .rbp) (by decide +kernel) h.rbp)⟩

end

#guard_axioms fold_made
#guard_axioms high_table

end ProverAsm.Whir.Open.RingTerms
