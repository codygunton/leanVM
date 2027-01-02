module

public import ProverAsm.Whir.Open.Claims.PushKit
import all ProverAsm.Whir.Open.Claims.Walks
import ProverAsm.Whir.Open.Blocks.Spec
import ProverAsm.Heavy

/-!
# A claim joins a pattern (x86-64)

`push_claim`: from directive 2777, where pattern `j` has the claim's low factors, to 2575: the claim's number is the last of the pattern's claims. Or the run ends at a refused allocation.

- `push_room`: to 2568, where the `Vec` of the claims has room (`AtRoom`).
- `push_write`: to 2575.
-/

namespace ProverAsm.Whir.Open.Claims

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Whir ProverAsm.Contract.Prove.Cut ProverAsm.Whir.Rec.Kit ProverAsm.Model.Whir.StackOpen
open ProverX64V3Clmul.Runtime (GrowOneAbortFor)
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)
open ProverAsm.Bus.X64 (wordAt_of_usizeAt usizeAt_of_wordAt)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

set_option linter.unusedSectionVars false
set_option Elab.async false

attribute [local irreducible] claimsAfter openClaims openPowers equalBlocks

@[expose] public section

/-- **Directive 2568**: pattern `j` at `q + 120 j` gets the claim, the `Vec` of its claims has room. -/
structure AtRoom [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (a : OpenArgs) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat)
    (e pt pw : BitVec 64 × Nat) (ct cw : Nat) (σ' : RtState) (own : List (BitVec 64 × Nat)) (i : Nat) (b q : BitVec 64) (j : Nat) (m : MachineData) : Prop where
  built : Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own [(b, 32 * a.μ)] (midTerms a i) (claimsAfter a (i + 1)).2.1.toList (claimWords a pw i) m
  vec : VecOfAt m.dmem (ofr m0 5296) q 120 8 (PatternAt m.dmem) (pats a i)
  room : ∃ cap, UsizeAt m.dmem (off (off q (120 * j)) 24) cap ∧ ((pats a i).getD j default).claims.length < cap
  r14 : reg m .r14 = off q (120 * j)
  r15 : reg m .r15 = BitVec.ofNat 64 ((pats a i).getD j default).claims.length
  rbx : reg m .rbx = b

end

public section

variable [Host] {rt : Runtime} {S S0 Sr : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : OpenArgs} {m0 m m' : MachineData} {k i j : Nat}
  {lines : Nat → BitVec 64 × Nat} {own own' x x' : List (BitVec 64 × Nat)} {e pt pw : BitVec 64 × Nat} {ct cw : Nat} {s0 st : MachineState} {b q : BitVec 64} {calls : List LibSite}
  {Te : Model.Whir.StackOpen.Terms} {F : List E} {more more' L : List (Nat × Nat)}

local notation "Built'" => Built rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw

theorem usize_label : ProverX64V3Clmul.Runtime.GrowOneVerifier.entryLabel ∈ (((callsIn code 0 code.length).filterMap (·.2)).filter fun l ↦ l ∉ stopEntries ∧ '@' ∉ l.toList).dedup :=
  callee_of_site 2782 (by decide +kernel) (by decide +kernel)

/-- **The `Vec` of pattern `j`'s claims**, and the blocks of it and of the patterns' buffer. -/
theorem _root_.ProverAsm.Whir.Open.Built.claims_vec (B : Built' σ' own x Te F more m) (hv : VecOfAt m.dmem (ofr m0 5296) q 120 8 (PatternAt m.dmem) Te.patterns) (hj : j < Te.patterns.length) :
    (∃ c ∈ own, c ∈ vecBlock m.dmem (ofr m0 5296) 120 ∧ c ∉ vecBlock m.dmem (off (off q (120 * j)) 24) 8 ∧ c.1 = q ∧ 120 * Te.patterns.length ≤ c.2) ∧
      ∃ cp, VecOfAt m.dmem (off (off q (120 * j)) 24) cp 8 8 (UsizeAt m.dmem) Te.patterns[j].claims := by
  obtain ⟨n1, n2⟩ := B.claims_nodup hv hj
  have n3 := List.nodup_append.mp (List.nodup_append.mp n1).2.1
  refine ⟨?_, (hv.2.2.2.2.2.2 j hj).2.1⟩
  rcases hv.held with h | ⟨c, hc, rfl, hn⟩
  · omega
  · exact ⟨c, n2 c (List.mem_append_right _ (List.mem_append_left _ hc)), hc, fun hx ↦ n3.2.2 c hc c hx rfl, rfl, hn⟩

theorem set_same {ps : List Pattern} (hj : j < ps.length) : ps.set j { ps[j] with claims := ps[j].claims } = ps := List.set_getElem_self hj

/-- **Room for the claim**, from directive 2777 to 2568. -/
theorem push_room (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hg : GrowOneAbortFor ProverX64V3Clmul.Runtime.GrowOneVerifier.entryLabel 8 8 rt Sr) (hSr : Sr + (openFrame + 8) ≤ S) (hn : a.rest.length + 1 ≤ maxStackedClaims)
    (hi : i < a.rest.length) (hj : j < (pats a i).length) (B : Built' σ' own [(b, 32 * a.μ)] (midTerms a i) (claimsAfter a (i + 1)).2.1.toList (claimWords a pw i) st.data) (rbx : reg st.data .rbx = b)
    (hv : VecOfAt st.data.dmem (ofr m0 5296) q 120 8 (PatternAt st.data.dmem) (pats a i)) (r14 : reg st.data .r14 = off q (120 * j)) (hpc : st.pc = Host.addrOf (k + 2777)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ StageStop (openStage k calls) s0 z ∨ (Reaches s0 z ∧ z.pc = Host.addrOf (k + 2568) ∧ ∃ σ2 own2,
      AtRoom rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ2 own2 i b q j z.data)) st := by
  have hF : openFrame = 18056 := rfl
  have hS := E.stack
  have hm : maxStackedClaims = 512 := rfl
  obtain ⟨b1, -, -⟩ := Blocks.stack_facts E.pre
  have hsz := after_sizes (a := a) b1 (Nat.le_of_lt hi)
  have hsc : ((pats a i)[j]).claims.length ≤ i := (hsz.each _ (List.getElem_mem hj)).2.1
  have egd : (pats a i).getD j default = (pats a i)[j] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  obtain ⟨⟨c, c1, c2, c3, c4, c5⟩, cp, hc⟩ := B.claims_vec (Te := midTerms a i) hv hj
  obtain ⟨n1, n2⟩ := B.claims_nodup (Te := midTerms a i) hv hj
  have hc : VecOfAt st.data.dmem (off (off q (120 * j)) 24) cp 8 8 (UsizeAt st.data.dmem) (pats a i)[j].claims := hc
  have c5 : 120 * (pats a i).length ≤ c.2 := c5
  obtain ⟨⟨cap, h0, h1, h2⟩, h3, h4, -⟩ := id hc
  have hs : Seen S m0 16 st.data.dmem (off q (120 * j), 120) := c4 ▸ clr_own E (kept_clr E.home (by omega) B.mid.kept) c1 (by omega) (by decide)
  generalize hlen : (pats a i)[j].claims.length = len at *
  have w1 := wordAt_of_usizeAt h0
  have w2 := wordAt_of_usizeAt h4
  rw [off_off] at w2
  let g := ghosts m0 openFrame [off q (120 * j), b, BitVec.ofNat 64 len, BitVec.ofNat 64 cap]
  have hrs : tU.regions g = frameReg m0 openFrame 16 :: [(off q (120 * j), 120)] := rfl
  have hcmp : CmpOp.eq.apply .W64 (BitVec.ofNat 64 len) (BitVec.ofNat 64 cap) = decide (len = cap) := eqN (by omega) (by omega)
  refine built_go E B [] (fun _ hb ↦ (nomatch hb)) wU hrs ⟨hs, trivial⟩ (List.pairwise_singleton _ _) hpc rfl ⟨r14.trans (int0 _).symm, rbx, trivial⟩ ⟨word_of (natW (by omega)) w2, word_of (natW (by omega)) w1, trivial⟩
    trivial trivial trivial trivial ⟨trivial, rfl, trivial⟩ hr ⟨fun z hl hz hK ↦ ?_, fun z hl hz hK ↦ ?_, trivial⟩
  · have h5 : (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 len) (BitVec.ofNat 64 cap)) = true := hl.2.1.1
    rw [hcmp] at h5
    have h5 := of_decide_eq_false ((Bool.not_eq_true' _).mp h5)
    have B2 := B.leaf (more' := claimWords a pw i) hK (fun _ hb ↦ (nomatch hb)) [] (by decide +kernel) (by decide +kernel) (fun _ h ↦ (nomatch h)) (by decide +kernel) rfl (fun _ h ↦ h)
    obtain ⟨-, k2, -⟩ := hK (o := 8) (f' := openFrame) [] (by decide +kernel) (Nat.add_comm _ _) (by decide +kernel) (fun _ h ↦ (nomatch h))
    have he : Eqs st.data.dmem z.data.dmem (ofr m0 5296) 24 := Eqs.ofFrame k2.frame (by decide +kernel) (by decide)
    have ho : OwnSame own st.data.dmem z.data.dmem := k2.held.sub fun b hb ↦ List.mem_filter.mpr ⟨hb, rfl⟩
    have hv2 := (patterns_keep hv he (ho.sub fun b hb ↦ (B.pats b hb).1)).1
    refine .done _ (.inr ⟨hz, hl.2.2, σ', own, B2, hv2, ⟨cap, ?_, by rw [egd]; omega⟩, (go_reg hl .r14 (.ptr 1 0) (by decide +kernel) (int0 _)), (go_reg hl .r15 (.var 20) (by decide +kernel) (by rw [egd, hlen]; rfl)), go_reg hl .rbx (.var 19) (by decide +kernel) rfl⟩)
    exact Moves.usize (fun t ht ↦ by
      rw [off_off, ← c4, off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact ho c c1 _ (inRange_lt' (by omega))) h0
  -- The `Vec` is full.
  have h5 : (!CmpOp.eq.apply .W64 (BitVec.ofNat 64 len) (BitVec.ofNat 64 cap)) = false := hl.2.1.1
  rw [hcmp] at h5
  have h5 : len = cap := of_decide_eq_true (by simpa using h5)
  subst h5
  obtain ⟨hk1, hs1⟩ := leaf_call hK [(0, 0, 8)] (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have ehd : ∀ {d : DataMem}, OwnSame own st.data.dmem d → Eqs st.data.dmem d (off (off q (120 * j)) 24) 24 := fun h t ht ↦ by
    rw [off_off, ← c4, off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h c c1 _ (inRange_lt' (by omega))
  have he := ehd hs1.held
  have hbe := vecBlock_same he 8
  have hvz : VecOfAt z.data.dmem (off (off q (120 * j)) 24) cp 8 8 (UsizeAt z.data.dmem) (pats a i)[j].claims :=
    vec_keep_plain hc he (hs1.held.sub fun b hb ↦ n2 b (List.mem_append_right _ (List.mem_append_right _ hb))) fun _ _ h hx ↦ h.usize hx
  have hold : ∀ b ∈ vecBlock z.data.dmem (off (off q (120 * j)) 24) 8, b ∈ own := fun b hb ↦ n2 b (List.mem_append_right _ (List.mem_append_right _ (hbe ▸ hb)))
  have hspot := spot_block (Sr := Sr) (F := openFrame) E.home E.args hk1 (by decide) hSr hold c1 (hbe ▸ c3) (o := 120 * j + 24) (k := 16) (by omega)
  rw [c4, ← off_off] at hspot
  refine grow_step (v := off (off q (120 * j)) 24) (len := len) E.home E.args hg (by decide) (by decide) hSr (by decide) (by decide) hk1 hl.2.2.1 (go_reg hl .rdi (.ptr 1 24) (by decide +kernel) rfl) (he.sub (o := 0) (k := 8) (by decide) |> fun h ↦ (by rw [off_zero] at h; exact h.usize h0))
    ((he.sub (o := 8) (by decide)).usize h3) (by omega) hold hspot hz (fun r σ2 p' hpc2 _ hst hr2 hk2 hfr u0 u1 hal hby ↦ ?_)
    fun y hy ha ↦ .inl (.sub (d := SubSite.place _ ProverX64V3Clmul.Runtime.AllocAbort) (by rw [Target.open_subs]; exact Target.stage_sub usize_label) hz hl.2.2.1 ⟨hy, ha⟩)
  have hne : (p', 8 * max (2 * len) 4) ∈ swapped own (vecBlock z.data.dmem (off (off q (120 * j)) 24) 8) [(p', 8 * max (2 * len) 4)] := mem_swapped.mpr (.inl List.mem_cons_self)
  obtain ⟨-, w3, w4, w5, -, -⟩ := own_live hk2 hne
  rw [hbe] at hk2 hfr
  have hnv : ∀ b ∈ own, b ≠ c → ∀ q', InRange b.1 b.2 q' → ¬ InRange (off (off q (120 * j)) 24) 16 q' := fun b hb hx q' h1 h2 ↦ hx (own_eq B.mid.kept hb c1 h1 (by
    obtain ⟨t, ht, rfl⟩ := range_ex h2
    rw [off_off, ← c4, off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_lt' (by omega)))
  have hsame : ∀ b ∈ own, b ∉ vecBlock st.data.dmem (off (off q (120 * j)) 24) 8 → b ≠ c → ∀ q', InRange b.1 b.2 q' → r.data.dmem.get? q' = st.data.dmem.get? q' := fun b hb hx hy q' h1 ↦
    (hst.own b hb (hbe ▸ hx) q' h1 (hnv b hb hy q' h1)).trans (hs1.held b hb q' h1)
  have hS2 : Same m0 a.ps [(0, 0)] (own.filter (· ∉ [(b, 32 * a.μ)] ++ (vecBlock st.data.dmem (ofr m0 5296) 120 ++ vecBlock st.data.dmem (off (off q (120 * j)) 24) 8))) st.data.dmem r.data.dmem := by
    refine ⟨(hs1.frame.trans hst.fr).mono rfl, fun b hb ↦ ?_, fun q hq ↦ (hst.ps q hq).trans (hs1.state q hq)⟩
    obtain ⟨y1, y2⟩ := List.mem_filter.mp hb
    have y2 := of_decide_eq_true y2
    exact hsame b y1 (fun h ↦ y2 (List.mem_append_right _ (List.mem_append_right _ h))) fun h ↦ y2 (List.mem_append_right _ (List.mem_append_left _ (h ▸ c2)))
  have he5 : Eqs st.data.dmem r.data.dmem (ofr m0 5296) 24 := Eqs.ofFrame hS2.frame (by decide +kernel) (by decide)
  have hvr : vecBlock r.data.dmem (off (off q (120 * j)) 24) 8 = [(p', 8 * max (2 * len) 4)] := by
    unfold vecBlock
    rw [usize_word u0, usize_word u1, ofNat_toNat', ite_eq_right (by omega)]
  have hole : Hole st.data.dmem r.data.dmem q (120 * (pats a i).length) (120 * j + 24) (120 * j + 48) := fun t ht hx ↦ by
    have hin : InRange c.1 c.2 (q + BitVec.ofNat 64 t) := c4 ▸ inRange_lt' (by omega)
    have hlt := (own_live B.mid.kept c1).2.2.2.2.2
    refine (hst.own c c1 (hbe ▸ c3) _ hin fun h ↦ ?_).trans (hs1.held c c1 _ hin)
    obtain ⟨u, hu, hy⟩ := range_ex h
    rw [off_off, off, BitVec.add_assoc, ← BitVec.ofNat_add] at hy
    have := off_inj hy (by omega) (by omega)
    omega
  have hmp : Mapped z.data.dmem cp (8 * (pats a i)[j].claims.length) := by
    rcases hvz.held with h | ⟨b', hb', rfl, hx⟩
    · exact fun t ht ↦ absurd ht (by rw [h]; exact Nat.not_lt_zero _)
    · exact fun t ht ↦ (own_live hk1 (hold b' hb')).1 t (by omega)
  have hvg : VecOfAt r.data.dmem (off (off q (120 * j)) 24) p' 8 8 (UsizeAt r.data.dmem) (pats a i)[j].claims := by
    refine vec_grown hvz u0 (by omega) (by omega) u1 (fun t ht ↦ ?_) w4 hal w3 (by rw [hlen]; exact hby) (fun _ _ h hx ↦ h.usize hx) hmp
    have hin : InRange c.1 c.2 (off (off (off q (120 * j)) 24) 16 + BitVec.ofNat 64 t) := by
      rw [off_off, off_off, ← c4, off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_lt' (by omega)
    refine hst.own c c1 (hbe ▸ c3) _ hin fun h ↦ ?_
    obtain ⟨u, hu, hy⟩ := range_ex h
    rw [show off (off (off q (120 * j)) 24) 16 + BitVec.ofNat 64 t = off (off q (120 * j)) 24 + BitVec.ofNat 64 (16 + t) by rw [BitVec.ofNat_add, ← BitVec.add_assoc]] at hy
    have := off_inj hy (by omega) (by omega)
    omega
  obtain ⟨B2, hv2⟩ := B.set_claims (Te := midTerms a i) (j := j) (L := [(0, 0)]) (x' := [(b, 32 * a.μ)]) (more' := claimWords a pw i) hv hj hk2 hS2 (by decide +kernel) (by decide +kernel) hole
    (by rw [hvr, vecBlock_same he5]; exact Swaps.grown n1 n2 hfr) ⟨p', hvg⟩ (hS2.words rfl fun w hw ↦ B.mid.more w hw)
  have es : (midTerms a i).patterns.set j { (midTerms a i).patterns[j] with claims := (pats a i)[j].claims } = pats a i := set_same hj
  rw [es] at hv2
  have et : { midTerms a i with patterns := (midTerms a i).patterns.set j { (midTerms a i).patterns[j] with claims := (pats a i)[j].claims } } = midTerms a i := by rw [es]; rfl
  rw [et] at B2
  have hpc3 : r.pc = Host.addrOf (k + 2783) := hpc2.trans hl.2.2.2
  have e14 := (hst.saved .r14 rfl).trans (go_reg hl .r14 (.ptr 1 0) (by decide +kernel) (int0 _))
  have e15 := (hst.saved .r15 rfl).trans (go_reg hl .r15 (.var 20) (by decide +kernel) rfl)
  have ebx := (hst.saved .rbx rfl).trans (go_reg hl .rbx (.var 19) (by decide +kernel) rfl)
  let g2 := ghosts m0 openFrame [off q (120 * j), BitVec.ofNat 64 len, b]
  have hrs2 : tUr.regions g2 = frameReg m0 openFrame 16 :: [] := rfl
  refine built_go E B2 [] (fun _ hb ↦ (nomatch hb)) wUr hrs2 trivial .nil hpc3 rfl ⟨e14, e15, ebx, trivial⟩ trivial trivial trivial trivial trivial ⟨trivial, trivial⟩ hr2 ⟨fun y hl hy hK ↦ ?_, trivial⟩
  have B3 := B2.leaf (more' := claimWords a pw i) hK (fun _ hb ↦ (nomatch hb)) [] (by decide +kernel) (by decide +kernel) (fun _ h ↦ (nomatch h)) (by decide +kernel) rfl (fun _ h ↦ h)
  obtain ⟨-, k2, -⟩ := hK (o := 8) (f' := openFrame) [] (by decide +kernel) (Nat.add_comm _ _) (by decide +kernel) (fun _ h ↦ (nomatch h))
  have ho := k2.held.sub fun b hb ↦ List.mem_filter.mpr ⟨hb, rfl⟩
  have hv3 := (patterns_keep hv2 (Eqs.ofFrame k2.frame (by decide +kernel) (by decide)) (ho.sub fun b hb ↦ (B2.pats b hb).1)).1
  refine .done _ (.inr ⟨hy, hl.2.2, σ2, _, B3, hv3, ⟨_, Moves.usize (fun t ht ↦ ?_) u0, by rw [egd]; omega⟩, go_reg hl .r14 (.var 18) (by decide +kernel) rfl, go_reg hl .r15 (.var 19) (by decide +kernel) (by rw [egd, hlen]; rfl), go_reg hl .rbx (.var 20) (by decide +kernel) rfl⟩)
  rw [off_off, ← c4, off, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact ho c (mem_swapped.mpr (.inr ⟨c1, c3⟩)) _ (inRange_lt' (by omega))

/-- **The claim is written**, from directive 2568 to 2575. -/
theorem push_write (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hn : a.rest.length + 1 ≤ maxStackedClaims) (hi : i < a.rest.length) (hf : FirstAt (pats a i) (lowF a i) j)
    (h : AtRoom rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own i b q j st.data) (hpc : st.pc = Host.addrOf (k + 2568)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ Reaches s0 z ∧ z.pc = Host.addrOf (k + 2575) ∧ AtIn rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own i b z.data) st := by
  have hF : openFrame = 18056 := rfl
  have hS := E.stack
  have hm : maxStackedClaims = 512 := rfl
  obtain ⟨b1, -, -⟩ := Blocks.stack_facts E.pre
  have hsz := after_sizes (a := a) b1 (Nat.le_of_lt hi)
  obtain ⟨hj, hjoin⟩ := addClaim_join hf
  have hsc : ((pats a i)[j]).claims.length ≤ i := (hsz.each _ (List.getElem_mem hj)).2.1
  have egd : (pats a i).getD j default = (pats a i)[j] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  obtain ⟨B, hv, ⟨cap, h0, h1⟩, r14, r15, rbx⟩ := h
  rw [egd] at h1 r15
  obtain ⟨⟨c, c1, c2, c3, c4, c5⟩, cp, hc⟩ := B.claims_vec (Te := midTerms a i) hv hj
  obtain ⟨n1, n2⟩ := B.claims_nodup (Te := midTerms a i) hv hj
  have hc : VecOfAt st.data.dmem (off (off q (120 * j)) 24) cp 8 8 (UsizeAt st.data.dmem) (pats a i)[j].claims := hc
  have c5 : 120 * (pats a i).length ≤ c.2 := c5
  obtain ⟨-, h3, h4, h6, h7, -, h8⟩ := id hc
  obtain ⟨len, hlen⟩ : ∃ n, (pats a i)[j].claims.length = n := ⟨_, rfl⟩
  rw [hlen] at h1 r15 h4 hsc
  have hclr := kept_clr E.home (by omega) B.mid.kept
  have hs : Seen S m0 16 st.data.dmem (off q (120 * j), 120) := c4 ▸ clr_own E hclr c1 (by omega) (by decide)
  -- The block of the claims.
  have hvb : vecBlock st.data.dmem (off (off q (120 * j)) 24) 8 = [(cp, 8 * cap)] := by
    unfold vecBlock
    rw [usize_word h0, usize_word h3, ofNat_toNat', ite_eq_right (by omega)]
  have d1 : (cp, 8 * cap) ∈ own := n2 _ (List.mem_append_right _ (List.mem_append_right _ (hvb ▸ List.mem_cons_self)))
  have hcd : c ≠ (cp, 8 * cap) := fun h ↦ c3 (h ▸ hvb ▸ List.mem_cons_self)
  have hs2 : Seen S m0 16 st.data.dmem (off cp (8 * len), 8) := clr_own E hclr d1 (by simp only; omega) (by decide)
  have hap : Apart (off q (120 * j)) 120 (off cp (8 * len)) 8 := c4 ▸ own_apart (a := a) B.mid.kept c1 d1 hcd (by omega) (by simp only; omega) (by decide) (by decide)
  have w1 := wordAt_of_usizeAt h3
  rw [off_off] at w1
  let g := ghosts m0 openFrame [off q (120 * j), off cp (8 * len), BitVec.ofNat 64 len, b, cp, BitVec.ofNat 64 i, a.stackVec]
  have hrs : tV.regions g = frameReg m0 openFrame 16 :: [(off q (120 * j), 120), (off cp (8 * len), 8)] := rfl
  refine built_go E B [c, (cp, 8 * cap)] (fun b hb ↦ ?_) wV hrs ⟨hs, hs2, trivial⟩ (List.pairwise_pair.mpr hap) hpc rfl ⟨r14.trans (int0 _).symm, r15, rbx, trivial⟩
    ⟨w1, word_in (n := 16) (B.word (o := 32) (v := i) (by simp [claimWords])) (natW (by omega)), word_in (n := 16) (B.late (o := 16) (v := a.stackVec.toNat) (by simp [openLate])) rfl, trivial⟩
    trivial ⟨?_, trivial⟩ trivial trivial ⟨trivial, trivial⟩ hr ⟨fun z hl hz hK ↦ ?_, trivial⟩
  · rcases List.mem_cons.mp hb with rfl | hb
    · exact c1
    · exact List.mem_singleton.mp hb ▸ d1
  · show BinOp.add.apply .W64 cp (BinOp.mul.apply .W64 (BitVec.ofNat 64 len) (BitVec.ofNat 64 8)) = off cp (8 * len) + BitVec.ofInt 64 0
    rw [int0, addW, mulW, ← BitVec.ofNat_mul, Nat.mul_comm]
  have hW : WritesIn tV g [c, (cp, 8 * cap)] [(1, 40, 48), (2, 0, 8)] := fun p hp ↦ by
    rcases List.mem_cons.mp hp with rfl | hp
    · refine .inr ⟨Nat.one_ne_zero, fun b' n hb' ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
      refine ⟨by decide, c, List.mem_cons_self, fun q' hq ↦ ?_⟩
      obtain ⟨t, ht, rfl⟩ := range_ex hq
      show InRange c.1 c.2 (off q (120 * j) + BitVec.ofNat 64 t)
      rw [← c4, off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_lt' (by omega)
    · obtain rfl := List.mem_singleton.mp hp
      refine .inr ⟨by decide, fun b' n hb' ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
      refine ⟨by decide, _, List.mem_cons_of_mem _ List.mem_cons_self, fun q' hq ↦ ?_⟩
      obtain ⟨t, ht, rfl⟩ := range_ex hq
      show InRange cp (8 * cap) (off cp (8 * len) + BitVec.ofNat 64 t)
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_lt' (by omega)
  obtain ⟨k1, k2, k3⟩ := hK (o := 8) (f' := openFrame) [(1, 40, 48), (2, 0, 8)] (by decide +kernel) (Nat.add_comm _ _) (by decide +kernel) hW
  have hin1 : ∀ {q'}, InRange (off q (120 * j)) 120 q' → InRange c.1 c.2 q' := fun hq ↦ by
    obtain ⟨t, ht, rfl⟩ := range_ex hq
    rw [← c4, off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_lt' (by omega)
  have hin2 : ∀ {q'}, InRange (off cp (8 * len)) 8 q' → InRange cp (8 * cap) q' := fun hq ↦ by
    obtain ⟨t, ht, rfl⟩ := range_ex hq
    rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact inRange_lt' (by omega)
  have hkeep : ∀ b ∈ own, ∀ q', InRange b.1 b.2 q' → ¬ InRange (off q (120 * j)) 120 q' → ¬ InRange (off cp (8 * len)) 8 q' → z.data.dmem.get? q' = st.data.dmem.get? q' := fun b hb q' hq h1 h2 ↦
    k3 q' (B.mid.kept.own_stk E.home hb hq) fun p hp _ b' n hb' ↦ by
      rcases List.mem_cons.mp hp with rfl | hp
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
        exact h1
      · obtain rfl := List.mem_singleton.mp hp
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
        exact h2
  have hlc := (own_live B.mid.kept c1).2.2.2.2.2
  have hld := (own_live B.mid.kept d1).2.2.2.2.2
  simp only at hld
  have e1 : Eqs st.data.dmem z.data.dmem (off (off q (120 * j)) 0) 40 := go_same hl (r := 1) (o := 0) (t := 40) rfl (by decide) (by decide +kernel)
  have e2 : Eqs st.data.dmem z.data.dmem (off (off q (120 * j)) 48) 72 := go_same hl (r := 1) (o := 48) (t := 72) rfl (by decide) (by decide +kernel)
  rw [off_zero] at e1
  have w40 := go_word' hl (r := 1) (o := 40) rfl (.bin .add .W64 (.var 20) (.lit 1)) (by decide +kernel) (x := BitVec.ofNat 64 (len + 1)) (by
    show BinOp.add.apply .W64 (BitVec.ofNat 64 len) (BitVec.ofNat 64 1) = _
    rw [addW, ← BitVec.ofNat_add])
  have wi := go_word' hl (r := 2) (o := 0) rfl (.var 23) (by decide +kernel) (x := BitVec.ofNat 64 i) rfl
  rw [natW (by omega)] at w40 wi
  rw [off_zero] at wi
  have hole : Hole st.data.dmem z.data.dmem q (120 * (pats a i).length) (120 * j + 24) (120 * j + 48) := fun t ht hx ↦ by
    have hin : InRange c.1 c.2 (q + BitVec.ofNat 64 t) := c4 ▸ inRange_lt' (by omega)
    by_cases h1 : 120 * j ≤ t ∧ t < 120 * j + 120
    · by_cases h2 : t < 120 * j + 24
      · have := e1 (t - 120 * j) (by omega)
        rwa [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 120 * j + (t - 120 * j) = t by omega] at this
      · have := e2 (t - 120 * j - 48) (by omega)
        rwa [off_off, off, BitVec.add_assoc, ← BitVec.ofNat_add, show 120 * j + 48 + (t - 120 * j - 48) = t by omega] at this
    · refine hkeep c c1 _ hin (fun h ↦ ?_) fun h ↦ hcd (own_eq B.mid.kept c1 d1 hin (hin2 h))
      obtain ⟨u, hu, hy⟩ := range_ex h
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add] at hy
      have := off_inj hy (by omega) (by omega)
      omega
  have hnew : VecOfAt z.data.dmem (off (off q (120 * j)) 24) cp 8 8 (UsizeAt z.data.dmem) ((pats a i)[j].claims ++ [i]) := by
    refine vec_snoc (cap := cap) ((e1.sub (o := 24) (k := 8) (by decide)).usize h0) (by omega) (by have := h0.1; have := (own_live B.mid.kept d1).2.2.2.1; simp only at this; omega)
      (by rw [off_off _ 24 8] at h3 ⊢; exact (e1.sub (o := 32) (k := 8) (by decide)).usize h3) ?_ h6 h7 (by unfold NoWrap; omega) (fun t ht ↦ ?_) ?_
    · rw [off_off, hlen]
      exact usizeAt_of_wordAt w40 (by omega)
    · refine Moves.usize (fun u hu ↦ ?_) (h8 t ht)
      have hin : InRange cp (8 * cap) (off cp (8 * t) + BitVec.ofNat 64 u) := by
        rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact inRange_lt' (by omega)
      refine hkeep _ d1 _ hin (fun h ↦ hcd (own_eq B.mid.kept c1 d1 (hin1 h) hin)) fun h ↦ ?_
      obtain ⟨w, hw, hy⟩ := range_ex h
      rw [off, off, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at hy
      have := off_inj hy (by omega) (by omega)
      omega
    · rw [hlen]
      exact usizeAt_of_wordAt wi (by omega)
  have hS2 : Same m0 a.ps [] (own.filter (· ∉ [(b, 32 * a.μ)] ++ (vecBlock st.data.dmem (ofr m0 5296) 120 ++ vecBlock st.data.dmem (off (off q (120 * j)) 24) 8))) st.data.dmem z.data.dmem := by
    refine ⟨k2.frame.mono rfl, k2.held.sub fun b hb ↦ ?_, k2.state⟩
    obtain ⟨y1, y2⟩ := List.mem_filter.mp hb
    refine List.mem_filter.mpr ⟨y1, decide_eq_true fun h ↦ of_decide_eq_true y2 (List.mem_append_right _ ?_)⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_append_left _ c2
    · exact List.mem_append_right _ (hvb ▸ h)
  have he5 : Eqs st.data.dmem z.data.dmem (ofr m0 5296) 24 := Eqs.ofFrame hS2.frame (by decide +kernel) (by decide)
  have he6 : vecBlock z.data.dmem (off (off q (120 * j)) 24) 8 = vecBlock st.data.dmem (off (off q (120 * j)) 24) 8 := by
    have x1 : Eqs st.data.dmem z.data.dmem (off (off (off q (120 * j)) 24) 8) 8 := by rw [off_off]; exact e1.sub (o := 32) (k := 8) (by decide)
    unfold vecBlock
    rw [Moves.word (e1.sub (o := 24) (k := 8) (by decide)), Moves.word x1]
  obtain ⟨B2, -⟩ := B.set_claims (Te := midTerms a i) (j := j) (L := []) (x' := [(b, 32 * a.μ)]) (more' := claimWords a pw i) hv hj k1 hS2 (by decide +kernel) (by decide +kernel) hole
    (by rw [he6, vecBlock_same he5]; exact Swaps.still n1 n2) ⟨cp, hnew⟩ (hS2.words rfl fun w hw ↦ B.mid.more w hw)
  refine .done _ ⟨hz, hl.2.2, ?_, go_reg hl .r12 (.var 23) (by decide +kernel) rfl, go_reg hl .rbx (.var 21) (by decide +kernel) rfl, go_reg hl .r15 (.var 24) (by decide +kernel) rfl⟩
  have et : { midTerms a i with patterns := (midTerms a i).patterns.set j { (midTerms a i).patterns[j] with claims := (pats a i)[j].claims ++ [i] } } = loopTerms a (i + 1) := by
    have h1 : (claimsAfter a (i + 1)).2.2 = _ := (congrArg (fun p : ClaimsState ↦ p.2.2) (claimsAfter_succ hi)).trans hjoin
    unfold loopTerms
    rw [h1]
    rfl
  rw [← et]
  exact B2

/-- **The claim joins pattern `j`**, from directive 2777 to 2575. -/
theorem push_claim (E : OpenEnv rt S σ T pool wp tb cell sc a m0 k) (hg : GrowOneAbortFor ProverX64V3Clmul.Runtime.GrowOneVerifier.entryLabel 8 8 rt Sr) (hSr : Sr + (openFrame + 8) ≤ S) (hn : a.rest.length + 1 ≤ maxStackedClaims)
    (hi : i < a.rest.length) (hf : FirstAt (pats a i) (lowF a i) j) (h : AtPart rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ' own i b (midTerms a i) (claimsAfter a (i + 1)).2.1.toList st.data)
    (hv : VecOfAt st.data.dmem (ofr m0 5296) q 120 8 (PatternAt st.data.dmem) (pats a i)) (r14 : reg st.data .r14 = off q (120 * j)) (hpc : st.pc = Host.addrOf (k + 2777)) (hr : Reaches s0 st) :
    Eventually (step1 Host.exe) (fun z ↦ StageStop (openStage k calls) s0 z ∨ (Reaches s0 z ∧ z.pc = Host.addrOf (k + 2575) ∧ ∃ σ2 own2, AtIn rt S σ T pool wp tb cell sc a m0 lines e pt pw ct cw σ2 own2 i b z.data)) st := by
  refine (push_room (calls := calls) E hg hSr hn hi (id hf).1 h.built h.rbx hv r14 hpc hr).bind fun z hz ↦ ?_
  rcases hz with hz | ⟨hz, hp, σ2, own2, h2⟩
  · exact .done _ (.inl hz)
  · exact (push_write E hn hi hf h2 hp hz).mono fun z ⟨r, p, h⟩ ↦ .inr ⟨r, p, σ2, own2, h⟩

end

#guard_axioms push_claim

end ProverAsm.Whir.Open.Claims
