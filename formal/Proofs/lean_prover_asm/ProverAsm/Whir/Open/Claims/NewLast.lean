module

public import ProverAsm.Whir.Open.Claims.NewPlace
import all ProverAsm.Whir.Open.Claims.Walks
import ProverAsm.Whir.Open.Blocks.Spec
import ProverAsm.Heavy

/-!
# A new pattern is the last of them (x86-64)

`pattern_placed`: from directive 2961 to 2575, the pattern goes from the frame to its place. `new_pattern`: all of a new pattern, from directive 2785 to 2575.
-/

namespace ProverAsm.Whir.Open.Claims

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit ProverAsm.Model.Whir.StackOpen
open ProverX64V3Clmul.Whir.ExtendTable (ExtendSpec)
open ProverX64V3Clmul.Runtime (GrowOneAbortFor)
open ProverAsm.Bus.X64 (wordAt_of_usizeAt usizeAt_of_wordAt)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

set_option linter.unusedSectionVars false
set_option Elab.async false

attribute [local irreducible] claimsAfter openClaims openPowers equalBlocks table

@[expose] public section

/-- The pattern that claim `i` makes. -/
def newPattern (a : OpenArgs) (i : Nat) : Pattern := { factors := lowF a i, claims := [i], low := table (lowF a i), active := #[] }

end

public section

section
variable {d : DataMem} {v p : BitVec 64} {c size : Nat}

theorem vecBlock_one (hc : UsizeAt d v c) (hp : UsizeAt d (off v 8) p.toNat) (h0 : c ≠ 0) : vecBlock d v size = [(p, size * c)] := by
  unfold vecBlock
  rw [usize_word hc, usize_word hp, ofNat_toNat', ite_eq_right h0]

theorem vecBlock_none (hc : UsizeAt d v 0) : vecBlock d v size = [] := by
  unfold vecBlock
  rw [usize_word hc, ite_eq_left rfl]

/-- A `Vec` of a packed form, its elements without a fact. -/
theorem packed_at {bytes : List UInt8} {al : Nat} (hc : UsizeAt d v c) (hp : UsizeAt d (off v 8) p.toNat) (hl : UsizeAt d (off v 16) c) (h63 : c < 2 ^ 63) (h0 : p ≠ 0) (ha : p.toNat % 64 = 0) (hw : NoWrap p (size * c)) (hb : BytesAt d p bytes) (e : al = c) :
    PackedAt d v size al bytes := by
  subst e
  exact ⟨p, ⟨⟨_, hc, by rw [List.length_replicate], h63⟩, hp, by rw [List.length_replicate]; exact hl, h0, ha, by rw [List.length_replicate]; exact hw, fun _ _ ↦ trivial⟩, hb⟩

end

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 m : MachineData} {k i pcap ke : Nat}
  {lines : Nat → BitVec 64 × Nat} {own x x' : List (BitVec 64 × Nat)} {e pt pw : BitVec 64 × Nat} {ct cw : Nat} {s0 st : MachineState} {calls : List LibSite} {b fb cb p1 p2 q : BitVec 64}
  {Te : Model.Whir.StackOpen.Terms} {F : List E} {more : List (Nat × Nat)}

local notation "New'" => AtNew rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw i b

/-- **The new pattern** from the fifteen words of its place. -/
theorem slot_pattern {d : DataMem} {s : BitVec 64} (b1 : 16 ≤ a.μ) (u : AllOf (fun w : Nat × Nat ↦ UsizeAt d (off s w.1) w.2)
      [(0, 10), (8, fb.toNat), (16, 10), (24, 1), (32, cb.toNat), (40, 1), (48, 128), (56, p2.toNat), (64, 128), (72, 128), (80, p1.toNat), (88, 128), (96, 0), (104, 1), (112, 0)])
    (hP : Parts a i fb p1 p2 d) (hcl : UsizeAt d cb i) (hca : cb.toNat % 8 = 0) {d0 : DataMem} (hlf : Mapped d0 fb 320 ∧ NoWrap fb 320 ∧ fb ≠ 0 ∧ 320 < 2 ^ 61 ∧ 0 < 320 ∧ fb.toNat + 320 < 2 ^ 64)
    (hlc : Mapped d0 cb 8 ∧ NoWrap cb 8 ∧ cb ≠ 0 ∧ 8 < 2 ^ 61 ∧ 0 < 8 ∧ cb.toNat + 8 < 2 ^ 64) (hl1 : Mapped d0 p1 24576 ∧ NoWrap p1 24576 ∧ p1 ≠ 0 ∧ 24576 < 2 ^ 61 ∧ 0 < 24576 ∧ p1.toNat + 24576 < 2 ^ 64)
    (hl2 : Mapped d0 p2 24576 ∧ NoWrap p2 24576 ∧ p2 ≠ 0 ∧ 24576 < 2 ^ 61 ∧ 0 < 24576 ∧ p2.toNat + 24576 < 2 ^ 64) :
    PatternAt d s (newPattern a i) ∧ patternBlocks d s = [(fb, 320), (cb, 8), (p2, 24576), (p1, 24576)] := by
  have hsz := low_size (i := i) b1
  have hten := lowF_length (i := i) b1
  obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, -⟩ := u
  simp only at u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13 u14
  rw [off_zero] at u0
  refine ⟨⟨⟨fb, ⟨10, u0, Nat.le_of_eq hten, by decide⟩, u1, hten.symm ▸ u2, hlf.2.2.1, hP.align.1, hten.symm ▸ hlf.2.1, hP.factors⟩,
    ⟨cb, ⟨1, u3, Nat.le_refl _, by decide⟩, by rw [off_off]; exact u4, by rw [off_off]; exact u5, hlc.2.2.1, hca, hlc.2.1, fun j hj ↦ ?_⟩,
    packed_at (c := 128) (p := p2) u6 (by rw [off_off]; exact u7) (by rw [off_off]; exact u8) (by decide) hl2.2.2.1 hP.align.2.2 hl2.2.1 hP.planar (congrArg (· / 8) hsz),
    packed_at (c := 128) (p := p1) u9 (by rw [off_off]; exact u10) (by rw [off_off]; exact u11) (by decide) hl1.2.2.1 hP.align.2.1 hl1.2.1 hP.pairs (congrArg (· / 8) hsz),
    ⟨1#64, ⟨0, u12, Nat.le_refl _, by decide⟩, by rw [off_off]; exact u13, by rw [off_off]; exact u14, by decide, by decide, (by decide : (1#64).toNat + 1 * 0 ≤ 2 ^ 64), fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩⟩, ?_⟩
  · obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
    rw [Nat.mul_zero, off_zero]
    exact hcl
  · unfold patternBlocks
    rw [vecBlock_one u0 u1 (by decide), vecBlock_one u3 (p := cb) (by rw [off_off]; exact u4) (by decide), vecBlock_one u6 (p := p2) (by rw [off_off]; exact u7) (by decide), vecBlock_one u9 (p := p1) (by rw [off_off]; exact u10) (by decide), vecBlock_none u12]
    rfl

/-- **One more pattern**: after a step that writes its place, behind the last one in the patterns' buffer at `q`, and the length. Its blocks `N` were among the body's others, `x`. -/
theorem _root_.ProverAsm.Whir.Open.Built.push_pattern {P : Pattern} {N : List (BitVec 64 × Nat)} {L more' : List (Nat × Nat)} {m' : MachineData} (B : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own x Te F more m)
    (hv : VecOfAt m.dmem (ofr m0 5296) q 120 8 (PatternAt m.dmem) Te.patterns) (c0 : UsizeAt m.dmem (ofr m0 5296) pcap) (hroom : Te.patterns.length < pcap)
    (k1 : CallKept rt S σ T pool wp tb cell sc openFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines own m') (k2 : Same m0 a.ps L (own.filter (· ∉ [(q, 120 * pcap)])) m.dmem m'.dmem) (hL : keepsBut L 48 72 = true)
    (he : Eqs m.dmem m'.dmem (ofr m0 5296) 16) (hlen : UsizeAt m'.dmem (off (ofr m0 5296) 16) (Te.patterns.length + 1)) (hmv : ∀ l < Te.patterns.length, Moves m.dmem m'.dmem (off q (120 * l)) (off q (120 * l)) 120)
    (hpat : PatternAt m'.dmem (off q (120 * Te.patterns.length)) P) (hN : patternBlocks m'.dmem (off q (120 * Te.patterns.length)) = N) (hpm : (x' ++ N).Perm x) (hm : ∀ w ∈ more', OfrWord m0 w.1 w.2 m') :
    Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own x' { Te with patterns := Te.patterns ++ [P] } F more' m' := by
  have hxo : ∀ c ∈ x, c ∈ own := fun c hc ↦ B.mid.held _ (List.mem_append_left _ hc)
  have hpats := B.pats
  have hnd : (x ++ (vecBlock m.dmem (ofr m0 5296) 120 ++ elemBlocks m.dmem (ofr m0 5296) Te.patterns.length)).Nodup := B.pats_nodup
  have hnv := List.nodup_append.mp (List.nodup_append.mp hnd).2.1
  obtain ⟨-, c3, c4, c5, c6, -, c8⟩ := id hv
  have hV : vecBlock m.dmem (ofr m0 5296) 120 = [(q, 120 * pcap)] := vecBlock_one c0 c3 (by omega)
  have hqo : (q, 120 * pcap) ∈ own := (hpats _ (List.mem_append_left _ (hV ▸ List.mem_cons_self))).1
  have hlq := own_live B.mid.kept hqo
  simp only at hlq
  have hnq : ∀ c ∈ own, c ≠ (q, 120 * pcap) → c ∈ own.filter (· ∉ [(q, 120 * pcap)]) := fun c hc hx ↦ List.mem_filter.mpr ⟨hc, decide_eq_true fun h ↦ hx (List.mem_singleton.mp h)⟩
  have hel : ∀ c ∈ elemBlocks m.dmem (ofr m0 5296) Te.patterns.length, c ∈ own.filter (· ∉ [(q, 120 * pcap)]) := fun c hc ↦ hnq c (hpats c (List.mem_append_right _ hc)).1 fun e ↦ hnv.2.2 c (hV ▸ e ▸ List.mem_cons_self) c hc rfl
  have c0' := (he.mono (k := 8) (by decide)).usize c0
  have c3' := (he.sub (o := 8) (k := 8) (by decide)).usize c3
  have hvn : VecOfAt m'.dmem (ofr m0 5296) q 120 8 (PatternAt m'.dmem) (Te.patterns ++ [P]) :=
    vec_snoc c0' hroom (by omega) c3' hlen c5 c6 (by unfold NoWrap; omega) (fun l hl' ↦ (c8 l hl').keep (hmv l hl') fun c hc ↦ k2.held c (hel c (List.mem_flatMap.mpr ⟨l, List.mem_range.mpr hl', by rwa [hv.base l rfl]⟩))) hpat
  have hV2 : vecBlock m'.dmem (ofr m0 5296) 120 = [(q, 120 * pcap)] := vecBlock_one c0' c3' (by omega)
  have hsr : Same m0 a.ps L (own.filter (· ∉ x ++ vecBlock m.dmem (ofr m0 5296) 120)) m.dmem m'.dmem := by
    refine ⟨k2.frame, k2.held.sub fun c hc ↦ ?_, k2.state⟩
    obtain ⟨y1, y2⟩ := List.mem_filter.mp hc
    exact hnq c y1 fun e ↦ of_decide_eq_true y2 (List.mem_append_right _ (hV ▸ e ▸ List.mem_cons_self))
  have hp2 : (x' ++ ([(q, 120 * pcap)] ++ N)).Perm (x ++ vecBlock m.dmem (ofr m0 5296) 120) := by
    rw [hV]
    refine (List.perm_append_comm.append_left x').trans ?_
    rw [← List.append_assoc]
    exact hpm.append_right _
  have hnd2 : (x ++ vecBlock m.dmem (ofr m0 5296) 120).Nodup := by
    rw [← List.append_assoc] at hnd
    exact (List.nodup_append.mp hnd).1
  refine B.set_patterns (old := vecBlock m.dmem (ofr m0 5296) 120) (new := [(q, 120 * pcap)] ++ N) (Q := elemBlocks m.dmem (ofr m0 5296) Te.patterns.length) k1 hsr hL
    ⟨fun _ hc _ ↦ hc, fun c hc ↦ (List.mem_append.mp (hp2.mem_iff.mp hc)).elim (hxo c) fun hc ↦ (hpats c (List.mem_append_left _ hc)).1, hp2.nodup_iff.mpr hnd2, fun c hc ↦ .inl (hp2.mem_iff.mp hc)⟩ (.refl _) ?_ ⟨q, hvn⟩ hm
  rw [List.length_append, List.length_singleton, patternsBlocks_succ, hvn.base _ rfl, hN, patternsBlocks_eq, hV2, elemBlocks_moved hv hvn hmv, List.append_assoc, List.append_assoc]
  exact List.perm_append_comm.append_left _

/-- **The pattern goes to its place**, from directive 2961 to 2575. -/
theorem pattern_placed (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hn : a.rest.length + 1 ≤ maxStackedClaims) (hi : i < a.rest.length) (hnone : ∀ j (h : j < (pats a i).length), (pats a i)[j].factors ≠ lowF a i)
    (h : New' σ' own (newBlocks a cb fb p1 p2 b) (slotHead cb fb p1 p2 ++ claimWords a pw i) st.data) (hp : Parts a i fb p1 p2 st.data.dmem) (hcl : UsizeAt st.data.dmem cb i) (hca : cb.toNat % 8 = 0)
    (hv : VecOfAt st.data.dmem (ofr m0 5296) q 120 8 (PatternAt st.data.dmem) (pats a i)) (c0 : UsizeAt st.data.dmem (ofr m0 5296) pcap) (hroom : (pats a i).length < pcap)
    (r14 : reg st.data .r14 = BitVec.ofNat 64 (pats a i).length) (r15 : reg st.data .r15 = a.stackVec) (hpc : st.pc = Host.addrOf (k + 2961)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ z.pc = Host.addrOf (k + 2575) ∧ AtIn rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own i b z.data) st := by
  have hF : openFrame = 18056 := rfl
  have hS := E.stack
  have hm : maxStackedClaims = 512 := rfl
  have b1 := (Blocks.stack_facts E.pre).1
  have hsz := low_size (i := i) b1
  have hcount : (pats a i).length ≤ i := (after_sizes (a := a) b1 (Nat.le_of_lt hi)).count
  have B := h.built
  have hxo : ∀ c ∈ newBlocks a cb fb p1 p2 b, c ∈ own := fun c hc ↦ B.mid.held _ (List.mem_append_left _ hc)
  have hpats : ∀ c ∈ patternsBlocks st.data.dmem (ofr m0 5296) (pats a i).length, c ∈ own ∧ c ∉ newBlocks a cb fb p1 p2 b := B.pats
  have hnd : (newBlocks a cb fb p1 p2 b ++ (vecBlock st.data.dmem (ofr m0 5296) 120 ++ elemBlocks st.data.dmem (ofr m0 5296) (pats a i).length)).Nodup := B.pats_nodup
  have hnv := List.nodup_append.mp (List.nodup_append.mp hnd).2.1
  obtain ⟨-, c3, c4, c5, c6, -, c8⟩ := id hv
  have hV : vecBlock st.data.dmem (ofr m0 5296) 120 = [(q, 120 * pcap)] := vecBlock_one c0 c3 (by omega)
  have hqo : (q, 120 * pcap) ∈ own := (hpats _ (List.mem_append_left _ (hV ▸ List.mem_cons_self))).1
  have hlq := own_live B.mid.kept hqo
  simp only at hlq
  have w1 := wordAt_of_usizeAt c3
  have w2 := wordAt_of_usizeAt c4
  rw [ofr_off] at w1 w2
  generalize hnp : (pats a i).length = np at hcount hroom c4 w2 r14
  have hs := clr_own E (kept_clr E.home (by omega) B.mid.kept) hqo (o := 120 * np) (n := 120) (by simp only; omega) (by decide)
  let g := ghosts m0 openFrame [off q (120 * np), BitVec.ofNat 64 np, b, a.stackVec, q, BitVec.ofNat 64 i, BitVec.ofNat 64 10, fb, BitVec.ofNat 64 10, BitVec.ofNat 64 1, cb, BitVec.ofNat 64 1, BitVec.ofNat 64 128, p2, BitVec.ofNat 64 128, BitVec.ofNat 64 128, p1, BitVec.ofNat 64 128, BitVec.ofNat 64 0, BitVec.ofNat 64 1, BitVec.ofNat 64 0, BitVec.ofNat 64 np]
  have hrs : tDD.regions g = frameReg m0 openFrame 16 :: [(off q (120 * np), 120)] := rfl
  refine built_go E B [(q, 120 * pcap)] (fun c hc ↦ List.mem_singleton.mp hc ▸ hqo) wDD hrs ⟨hs, trivial⟩ (List.pairwise_singleton _ _) hpc rfl ⟨r14, h.rbx, r15, trivial⟩
    ⟨word_in (n := 16) (o := 5304) w1 rfl, word_in (n := 16) (B.word (o := 32) (v := i) (by simp [claimWords])) (natW (by omega)), word_in (n := 16) (o := 5312) w2 (natW (by omega)), word_in (n := 16) (B.word (o := 640) (v := 10) (by simp [slotHead])) rfl, word_in (n := 16) (B.word (o := 648) (v := fb.toNat) (by simp [slotHead])) rfl, word_in (n := 16) (B.word (o := 656) (v := 10) (by simp [slotHead])) rfl, word_in (n := 16) (B.word (o := 664) (v := 1) (by simp [slotHead])) rfl, word_in (n := 16) (B.word (o := 672) (v := cb.toNat) (by simp [slotHead])) rfl, word_in (n := 16) (B.word (o := 680) (v := 1) (by simp [slotHead])) rfl, word_in (n := 16) (B.word (o := 688) (v := 128) (by simp [slotHead])) rfl, word_in (n := 16) (B.word (o := 696) (v := p2.toNat) (by simp [slotHead])) rfl, word_in (n := 16) (B.word (o := 704) (v := 128) (by simp [slotHead])) rfl, word_in (n := 16) (B.word (o := 712) (v := 128) (by simp [slotHead])) rfl, word_in (n := 16) (B.word (o := 720) (v := p1.toNat) (by simp [slotHead])) rfl, word_in (n := 16) (B.word (o := 728) (v := 128) (by simp [slotHead])) rfl, word_in (n := 16) (B.word (o := 736) (v := 0) (by simp [slotHead])) rfl, word_in (n := 16) (B.word (o := 744) (v := 1) (by simp [slotHead])) rfl, word_in (n := 16) (B.word (o := 752) (v := 0) (by simp [slotHead])) rfl, trivial⟩
    trivial ⟨?_, trivial⟩ trivial trivial ⟨trivial, trivial⟩ hr ⟨fun z hl hz hK ↦ ?_, trivial⟩
  · show BinOp.add.apply .W64 q (BinOp.mul.apply .W64 (BitVec.ofNat 64 np) (BitVec.ofNat 64 120)) = off q (120 * np) + BitVec.ofInt 64 0
    rw [int0, addW, mulW, ← BitVec.ofNat_mul, Nat.mul_comm]
  have hW : WritesIn tDD g [(q, 120 * pcap)] [(0, 5320, 5328), (1, 0, 120)] := fun p hp ↦ by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact .inl ⟨rfl, by decide⟩
    · obtain rfl := List.mem_singleton.mp hp
      refine .inr ⟨by decide, fun b' n hb' ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
      refine ⟨by decide, _, List.mem_cons_self, fun q' hq ↦ ?_⟩
      obtain ⟨t, ht, rfl⟩ := range_ex hq
      show InRange q (120 * pcap) (off q (120 * np) + BitVec.ofNat 64 t)
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_lt' (by omega)
  obtain ⟨k1, k2, k3⟩ := hK (o := 8) (f' := openFrame) [(0, 5320, 5328), (1, 0, 120)] (by decide +kernel) (Nat.add_comm _ _) (by decide +kernel) hW
  have hnq : ∀ c ∈ own, c ≠ (q, 120 * pcap) → c ∈ own.filter (· ∉ [(q, 120 * pcap)]) := fun c hc hx ↦ List.mem_filter.mpr ⟨hc, decide_eq_true fun h ↦ hx (List.mem_singleton.mp h)⟩
  have hxq : ∀ c ∈ newBlocks a cb fb p1 p2 b, c ∈ own.filter (· ∉ [(q, 120 * pcap)]) := fun c hc ↦ hnq c (hxo c hc) fun e ↦ (List.nodup_append.mp hnd).2.2 c hc c (List.mem_append_left _ (hV ▸ e ▸ List.mem_cons_self)) rfl
  have hP := hp.keep b1 k2.held (hxq _ (by simp [newBlocks])) (hxq _ (by simp [newBlocks])) (hxq _ (by simp [newBlocks]))
  have hcl2 : UsizeAt z.data.dmem cb i := Moves.usize (fun t ht ↦ k2.held (cb, 8) (hxq _ (by simp [newBlocks])) _ (inRange_lt' ht)) hcl
  -- The pattern's fifteen words.
  have f : ∀ (o : Nat) (v : Sym) (n : Nat), hasWord tDD wDD.S0 1 o v = true → (v.eval (tDD.envAt k g st.data)).toNat = n → n < 2 ^ 64 → UsizeAt z.data.dmem (off (off q (120 * np)) o) n := fun o v n hh hx hn ↦
    usizeAt_of_wordAt (hx ▸ go_word' hl (r := 1) (o := o) rfl v hh rfl) hn
  have u0 := f 0 (.var 24) (10) (by decide +kernel) rfl (by decide)
  have u1 := f 8 (.var 25) (fb.toNat) (by decide +kernel) rfl (BitVec.isLt _)
  have u2 := f 16 (.var 26) (10) (by decide +kernel) rfl (by decide)
  have u3 := f 24 (.var 27) (1) (by decide +kernel) rfl (by decide)
  have u4 := f 32 (.var 28) (cb.toNat) (by decide +kernel) rfl (BitVec.isLt _)
  have u5 := f 40 (.var 29) (1) (by decide +kernel) rfl (by decide)
  have u6 := f 48 (.var 30) (128) (by decide +kernel) rfl (by decide)
  have u7 := f 56 (.var 31) (p2.toNat) (by decide +kernel) rfl (BitVec.isLt _)
  have u8 := f 64 (.var 32) (128) (by decide +kernel) rfl (by decide)
  have u9 := f 72 (.var 33) (128) (by decide +kernel) rfl (by decide)
  have u10 := f 80 (.var 34) (p1.toNat) (by decide +kernel) rfl (BitVec.isLt _)
  have u11 := f 88 (.var 35) (128) (by decide +kernel) rfl (by decide)
  have u12 := f 96 (.var 36) (0) (by decide +kernel) rfl (by decide)
  have u13 := f 104 (.var 37) (1) (by decide +kernel) rfl (by decide)
  have u14 := f 112 (.var 38) (0) (by decide +kernel) rfl (by decide)
  have hl' := fun {c : BitVec 64 × Nat} (hc : c ∈ newBlocks a cb fb p1 p2 b) ↦ own_live B.mid.kept (hxo c hc)
  obtain ⟨hpat, hN⟩ := slot_pattern b1 ⟨u0, u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14, trivial⟩ hP hcl2 hca (hl' (c := (fb, 320)) (by simp [newBlocks])) (hl' (c := (cb, 8)) (by simp [newBlocks])) (hl' (c := (p1, 24576)) (by simp [newBlocks]))
    (hl' (c := (p2, 24576)) (by simp [newBlocks]))
  -- The other patterns.
  have hmv : ∀ l < np, Moves st.data.dmem z.data.dmem (off q (120 * l)) (off q (120 * l)) 120 := fun l hl' t ht ↦ by
    have hin : InRange q (120 * pcap) (off q (120 * l) + BitVec.ofNat 64 t) := by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_lt' (by omega)
    refine k3 _ (B.mid.kept.own_stk E.home hqo hin) fun p hp h0 b' n hb' hx ↦ ?_
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h0 rfl
    · obtain rfl := List.mem_singleton.mp hp
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
      obtain ⟨u, hu, hy⟩ := range_ex hx
      have hy : off q (120 * l) + BitVec.ofNat 64 t = off q (120 * np) + BitVec.ofNat 64 u := hy
      rw [off, off, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at hy
      have := off_inj hy (by omega) (by omega)
      omega
  have hlen2 : UsizeAt z.data.dmem (off (ofr m0 5296) 16) ((pats a i).length + 1) := by
    rw [ofr_off, hnp]
    exact usizeAt_of_wordAt (go_word hrs hl 5312 (.bin .add .W64 (.var 19) (.lit 1)) (n := np + 1) (by decide +kernel) (by
      show (BinOp.add.apply .W64 (BitVec.ofNat 64 np) (BitVec.ofNat 64 1)).toNat = _
      rw [addW, ← BitVec.ofNat_add, natW (by omega)])) (by omega)
  have B2 := B.push_pattern (P := newPattern a i) (x' := [(b, 32 * a.μ)]) (more' := claimWords a pw i) hv c0 (hnp.symm ▸ hroom) k1 k2 (by decide +kernel) (Eqs.ofFrame k2.frame (by decide +kernel) (by decide)) hlen2 (fun l hl ↦ hmv l (hnp ▸ hl))
    (hnp.symm ▸ hpat) (hnp.symm ▸ hN) (List.perm_iff_count.mpr fun c ↦ by
      simp only [newBlocks, List.count_append, List.count_cons, List.count_nil]
      omega) (k2.words rfl fun w hw ↦ B.mid.more w (List.mem_append_right _ hw))
  refine .done _ ⟨hz, hl.2.2, ?_, go_reg hl .r12 (.var 23) (by decide +kernel) rfl, go_reg hl .rbx (.var 20) (by decide +kernel) rfl, go_reg hl .r15 (.var 21) (by decide +kernel) rfl⟩
  have et : { midTerms a i with patterns := pats a i ++ [newPattern a i] } = loopTerms a (i + 1) := by
    have h1 : (claimsAfter a (i + 1)).2.2 = _ := (congrArg (fun p : ClaimsState ↦ p.2.2) (claimsAfter_succ hi)).trans (addClaim_new hnone)
    unfold loopTerms
    rw [h1]
    rfl
  rw [← et]
  exact B2

/-- **A new pattern for claim `i`**, from directive 2785 to 2575, where no pattern has the claim's low factors. -/
theorem new_pattern (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hmal : MallocSpec rt Sr) (hmem : PosixMemalignSpec rt Sr) (hfree : FreeSpec rt Sr) (hcpy : MemcpySpec rt Sr) (hx : ExtendSpec ke rt Sr)
    (hg : GrowOneAbortFor ProverX64V3Clmul.Whir.BasisRingGrowOne.entryLabel 120 8 rt Sr) (hSr : Sr + (openFrame + 8) ≤ S) (hn : a.rest.length + 1 ≤ maxStackedClaims) (hi : i < a.rest.length)
    (hnone : ∀ j (h : j < (pats a i).length), (pats a i)[j].factors ≠ lowF a i) (h : AtPart rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own i b (midTerms a i) (claimsAfter a (i + 1)).2.1.toList st.data)
    (rbp : reg st.data .rbp = BitVec.ofNat 64 10) (hpc : st.pc = Host.addrOf (k + 2785)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ StageStop (openStage k calls) s0 z ∨ (Reaches s0 z ∧ z.pc = Host.addrOf (k + 2575) ∧ ∃ σ2 own2, AtIn rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ2 own2 i b z.data)) st := by
  refine (table_made (calls := calls) E hx hSr h rbp hpc hr).bind fun z hz ↦ ?_
  rcases hz with hz | ⟨r1, c1, σ1, own1, tp, cap, h1, k1, k1', k2⟩
  · exact .done _ (.inl hz)
  refine (pairs_made (calls := calls) E hmem hSr h1 k1 k1' k2 c1 r1).bind fun z hz ↦ ?_
  rcases hz with hz | ⟨r2, c2, σ2, own2, p1, h2, k3, k4, k5, k6, k7⟩
  · exact .done _ (.inl hz)
  refine (planar_made (calls := calls) E hmem hSr h2 k1 k3 k4 k6 k7 c2 r2).bind fun z hz ↦ ?_
  rcases hz with hz | ⟨r3, c3, σ3, own3, p2, h3, l1, l2, l3, l4, l5, l6, l7⟩
  · exact .done _ (.inl hz)
  refine (table_freed E hfree hSr h3 k1 k1' l1 l2 l4 l5 l6 l7 c3 r3).bind fun z ⟨r4, c4, σ4, own4, h4, n1, n2, n3⟩ ↦ ?_
  refine (factors_made (calls := calls) E hmal hcpy hSr h4 n1 n2 ⟨k5, l3⟩ n3 c4 r4).bind fun z hz ↦ ?_
  rcases hz with hz | ⟨r5, c5, σ5, own5, fb, h5, o1, o2, o3, o4⟩
  · exact .done _ (.inl hz)
  refine (claim_made (calls := calls) E hmal hSr h5 o1 o2 o3 o4 c5 r5).bind fun z hz ↦ ?_
  rcases hz with hz | ⟨r6, c6, σ6, own6, cb, h6, q1, q2, q3, q4, q5⟩
  · exact .done _ (.inl hz)
  refine (pattern_framed (calls := calls) E hg hSr hn hi h6 q1 q3 q4 q5 c6 r6).bind fun z hz ↦ ?_
  rcases hz with hz | ⟨r7, c7, σ7, own7, q, pcap, h7, s1, s2, s3, s4, s5, s6, s7⟩
  · exact .done _ (.inl hz)
  exact (pattern_placed E hn hi hnone h7 s1 s2 q2 s3 s4 s5 s6 s7 c7 r7).mono fun z ⟨r, c, h⟩ ↦ .inr ⟨r, c, σ7, own7, h⟩

end

#guard_axioms new_pattern

end ProverAsm.Whir.Open.Claims
