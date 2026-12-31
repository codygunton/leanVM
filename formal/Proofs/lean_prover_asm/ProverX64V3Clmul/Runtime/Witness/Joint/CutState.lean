module

public import ProverX64V3Clmul.Execute.ExecOnce.PostCut
import ProverAsm.Runtime.DispatchRt
import ProverAsm.Runtime.Ranges

/-!
# `execute_once` at a cut past the dispatch, from its memory

`at_cut`: a state is at a cut of `execute_once` past the dispatch (`AtD`) if the frame has the cut's words, the registers have
the cut's values, and no other byte has changed but the heap's. A run gives this fact along the way; here it is
for a memory that is built.
-/

namespace ProverX64V3Clmul.Runtime.Witness.Joint

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Execute.SegRun (Fr)
open ProverX64V3Clmul.Execute.ExecOnce

public section

variable [Host] {k : Nat} {c : Call}

/-- **A state at the cut `B`.** `hg`: the ghosts of the cut's regions are the entry's objects. -/
theorem at_cut (he : Entry c) (hl : EoLabRo c) {B : Cut2} (hrs : B.rs = rs2) (hro : B.ro = ro2) (hlb : B.labels = labels2) (hbd : B.bounds = frameAl)
    (hal : B.aliases = []) (hvr : B.vregs = []) (hdr : B.dirty = lim0) (hbn : B.born = [])
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState} (hfx : Fixed c.m0 frameSize g)
    (hg : (rs2.map fun p ↦ (g p.1, p.2)) = entry.regions (gE c) ++ labRs)
    (hpc : st.pc = Host.addrOf (k + B.i)) (hregs : ∀ p ∈ B.regs, st.data.regs.get64 p.1 = p.2.eval (B.envAt k g st.data))
    (hfw : ∀ w ∈ B.words, w.r = 0 → ∀ i < w.n, st.data.dmem.get? (c.fr.base + BitVec.ofNat 64 (w.off + i)) = some (Sym.byteOf (w.v.eval (B.envAt k g st.data)) i))
    (hw0 : ∀ w ∈ B.words, w.r = 0 ∨ w ∈ gotWs ∨ w ∈ anonWords) (hk : Kept c.m0.dmem st.data.dmem)
    (hoff : ∀ q, ¬ c.fr.Heapish q → ¬ InRange c.fr.base frameSize q → st.data.dmem.get? q = c.m0.dmem.get? q) (hP : P g st.data) :
    AtD k c (fun _ ↦ False) B P g st := by
  have hreg : B.regions g = entry.regions (gE c) ++ labRs := by rw [Cut.regions, hrs]; exact hg
  have hA := entry_at (k := k) he (H := fun g a ↦ heap c g a ∨ False)
  have hlen : (entry.regions (gE c)).length = 10 := rfl
  have harea : ∀ r ∈ labRs, c.fr.Area r.1 r.2 := fun r hr ↦ by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hl.table
    · rw [List.mem_singleton.mp hr]
      exact hl.lcpi
  have hcase : ∀ {r : Nat} {b : BitVec 64} {n : Nat}, (B.regions g)[r]? = some (b, n) → (r < 10 ∧ (entry.regions (gE c))[r]? = some (b, n)) ∨ ((r = 10 ∨ r = 11) ∧ (b, n) ∈ labRs) := fun {r b n} hr ↦ by
    rw [hreg] at hr
    by_cases h1 : r < 10
    · exact .inl ⟨h1, by rwa [List.getElem?_append_left (by rw [hlen]; exact h1)] at hr⟩
    · rw [List.getElem?_append_right (by rw [hlen]; omega), hlen] at hr
      have hm := List.mem_of_getElem? hr
      obtain ⟨h2, -⟩ := List.getElem?_eq_some_iff.1 hr
      have h2 : r - 10 < 2 := h2
      exact .inr ⟨by omega, hm⟩
  have hclean : ∀ {r : Nat} {b : BitVec 64} {n : Nat}, (B.regions g)[r]? = some (b, n) → c.fr.Clean b n := fun hr ↦
    (hcase hr).elim (fun h ↦ entry_clean he h.2) fun h ↦ he.ok.clean_of_area (harea _ h.2)
  have base : ∀ {r : Nat} {b : BitVec 64} {n : Nat}, (entry.regions (gE c) ++ labRs)[r]? = some (b, n) → (B.envAt k g st.data).base r = b := fun {r b n} h ↦
    Env.base_eq (n := n) (by show (B.regions g)[r]? = _; rw [hreg]; exact h)
  have hb0 : (B.envAt k g st.data).base 0 = c.fr.base := base (r := 0) rfl
  have hb11 : (B.envAt k g st.data).base 11 = addrOf lcpi0 := base (r := 11) rfl
  have hb10 : (B.envAt k g st.data).base 10 = addrOf anon15 := base (r := 10) rfl
  -- an area's bytes are the entry's
  have same : ∀ {b : BitVec 64} {n : Nat}, c.fr.Clean b n → Apart b n c.fr.base (frameSize + 8) → ∀ i < n, st.data.dmem.get? (b + BitVec.ofNat 64 i) = c.m0.dmem.get? (b + BitVec.ofNat 64 i) :=
    fun {b n} hc ha i hi ↦ hoff _ (fun h ↦ Fr.heapish_not_clean h hc hi rfl) fun h ↦
      ProverAsm.Runtime.not_both_of_apart ha hc.1 he.ok.frame_clean.1 (ProverAsm.Runtime.inRange_add hi) (by
        unfold InRange at h ⊢
        exact Nat.lt_of_lt_of_le h (by omega))
  have hlab : ∀ r ∈ labRs, ∀ i < r.2, st.data.dmem.get? (r.1 + BitVec.ofNat 64 i) = c.m0.dmem.get? (r.1 + BitVec.ofNat 64 i) := fun r hr ↦
    same (he.ok.clean_of_area (harea r hr)) (he.ok.area_frame (harea r hr)).symm
  have hbase16 : c.fr.base.toNat % 16 = 8 := by
    have h1 := he.ok.rsp_toNat.1
    have h2 : c.fr.base.toNat = (rspOf c.m0).toNat - frameSize := he.ok.rsp_toNat.2.2.2
    have h3 := he.align
    have hF : frameSize = 2896 := rfl
    have hS : frameSize ≤ (rspOf c.m0).toNat := Nat.le_trans (Nat.le_add_left _ _) h1
    rw [hF] at h2 hS
    clear h1
    omega
  refine
    { pc := hpc
      fixed := hfx
      wf := ⟨fun r b n hr ↦ (hclean hr).1, fun r b n hr i hi ↦ hk _ ((hclean hr).2.1 i hi), fun r r' b b' n n' hro' hne hr hr' ↦ ?_⟩
      m := Cut2.match_of hregs (fun w hw j hj ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ by rw [hal] at hp; cases hp) (fun p hp ↦ by rw [hvr] at hp; cases hp) (fun q hq ↦ ?_)
      kept := Kept.toRel hk
      frame := fun a ha ↦ ?_
      outer := fun r b n hr _ i hi ↦ (hclean hr).2.2 i hi
      born := fun r hr ↦ by rw [hbn] at hr; cases hr
      p := hP }
  · -- the writable regions are apart from the others
    have hro' : r ∉ ro2 := by rw [← hro]; exact hro'
    rcases hcase hr with ⟨hr1, h1⟩ | ⟨hr1, -⟩
    · rcases hcase hr' with ⟨-, h2⟩ | ⟨-, h2⟩
      · exact hA.wf.disjointOf r r' b b' n n' (fun hm ↦ hro' (List.mem_append_left _ hm)) hne h1 h2
      · have hcs : ∀ r < 10, r ∉ ro2 → r = 0 ∨ r = 1 ∨ r = 4 := by decide
        rw [entry_regions] at h1
        rcases hcs r hr1 hro' with rfl | rfl | rfl
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
          exact he.ok.area_frame (harea _ h2)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
          exact hl.res _ h2
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
          exact hl.vec _ h2
    · refine absurd (?_ : r ∈ ro2) hro'
      rcases hr1 with rfl | rfl <;> decide
  · -- the words
    show st.data.dmem.get? ((B.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + j)) = some (Sym.byteOf (w.v.eval (B.envAt k g st.data)) j)
    by_cases h0 : w.r = 0
    · rw [h0, hb0]
      exact hfw w hw h0 j hj
    rcases (hw0 w hw).resolve_left h0 with hw | hw
    · have hgw : ∃ l ∈ gotSyms, ∃ r, (entry.regions (gE c) ++ labRs)[r]? = some (gotAddr l, 8) ∧ w = ⟨r, 0, 8, .label l⟩ := by
        rw [show gotWs = [⟨5, 0, 8, .label "malloc"⟩, ⟨6, 0, 8, .label "calloc"⟩, ⟨7, 0, 8, .label "free"⟩,
          ⟨8, 0, 8, .label "memcpy"⟩, ⟨9, 0, 8, .label "bcmp"⟩] from by decide +kernel] at hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl
        · exact ⟨"malloc", by decide, 5, rfl, rfl⟩
        · exact ⟨"calloc", by decide, 6, rfl, rfl⟩
        · exact ⟨"free", by decide, 7, rfl, rfl⟩
        · exact ⟨"memcpy", by decide, 8, rfl, rfl⟩
        · exact ⟨"bcmp", by decide, 9, rfl, rfl⟩
      obtain ⟨l, hls, r, hr, rfl⟩ := hgw
      have hrs' : ∀ l ∈ gotSyms, l ∈ runtimeSyms := by decide
      show st.data.dmem.get? ((B.envAt k g st.data).base r + BitVec.ofNat 64 (0 + j)) = some (Sym.byteOf (Kraken.label! l).toBitVec j)
      have hcl : c.fr.Clean (gotAddr l) 8 := he.ok.got_clean (hrs' l hls)
      have hap : Apart (gotAddr l) 8 c.fr.base (frameSize + 8) := by
        have hrs2 : ∀ r, (entry.regions (gE c) ++ labRs)[r]? = some (gotAddr l, 8) → 0 < r ∧ r < 10 → Apart (gotAddr l) 8 c.fr.base (frameSize + 8) := fun r h hr ↦ by
          have h' : (entry.regions (gE c))[r]? = some (gotAddr l, 8) := by rwa [List.getElem?_append_left (by rw [hlen]; exact hr.2)] at h
          exact (show Apart c.fr.base (frameSize + 8) (gotAddr l) 8 from hA.wf.disjointOf 0 r _ _ _ _ (by show 0 ∉ baseRo; decide) (by have := hr.1; omega) (by exact (rfl : (entry.regions (gE c))[0]? = some (c.fr.base, frameSize + 8))) h').symm
        have hcs : r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 := by
          have := hw
          rw [show gotWs = [⟨5, 0, 8, .label "malloc"⟩, ⟨6, 0, 8, .label "calloc"⟩, ⟨7, 0, 8, .label "free"⟩,
            ⟨8, 0, 8, .label "memcpy"⟩, ⟨9, 0, 8, .label "bcmp"⟩] from by decide +kernel] at this
          simp only [List.mem_cons, List.not_mem_nil, or_false, Write.mk.injEq] at this
          omega
        exact hrs2 r hr ⟨by omega, by omega⟩
      rw [base hr, Nat.zero_add, same hcl hap j hj]
      exact byte_of_word (he.ok.2.2.2.2.1.1 l (hrs' l hls)).1 hj
    · have hw' : w = ⟨10, 0, 8, .label anon14⟩ ∨ w = ⟨10, 8, 8, .lit 0⟩ ∨ w = ⟨10, 16, 8, .lit 0⟩ ∨
          w = ⟨10, 24, 8, .lit 0⟩ ∨ w = ⟨11, 0, 8, .lit 0⟩ ∨ w = ⟨11, 8, 8, .lit 18446744073709551615⟩ := by
        rw [anonWords] at hw
        simpa only [List.mem_cons, List.not_mem_nil, or_false] using hw
      have m1 : (addrOf anon15, 32) ∈ labRs := List.mem_cons_self
      have m2 : (addrOf lcpi0, 16) ∈ labRs := List.mem_cons_of_mem _ List.mem_cons_self
      rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        have hj8 : j < 8 := hj
        obtain ⟨w1, w2, w3, w4⟩ := hl.words hj8
      · show st.data.dmem.get? ((B.envAt k g st.data).base 10 + BitVec.ofNat 64 (0 + j)) = some (Sym.byteOf (addrOf anon14) j)
        rw [hb10, Nat.zero_add, hlab _ m1 j (by dsimp only; omega)]
        exact w1
      · show st.data.dmem.get? ((B.envAt k g st.data).base 10 + BitVec.ofNat 64 (8 + j)) = some (Sym.byteOf 0#64 j)
        rw [hb10, hlab _ m1 (8 + j) (by dsimp only; omega)]
        exact w2 0 (by decide)
      · show st.data.dmem.get? ((B.envAt k g st.data).base 10 + BitVec.ofNat 64 (16 + j)) = some (Sym.byteOf 0#64 j)
        rw [hb10, hlab _ m1 (16 + j) (by dsimp only; omega)]
        exact w2 1 (by decide)
      · show st.data.dmem.get? ((B.envAt k g st.data).base 10 + BitVec.ofNat 64 (24 + j)) = some (Sym.byteOf 0#64 j)
        rw [hb10, hlab _ m1 (24 + j) (by dsimp only; omega)]
        exact w2 2 (by decide)
      · show st.data.dmem.get? ((B.envAt k g st.data).base 11 + BitVec.ofNat 64 (0 + j)) = some (Sym.byteOf 0#64 j)
        rw [hb11, Nat.zero_add, hlab _ m2 j (by dsimp only; omega)]
        exact w3
      · show st.data.dmem.get? ((B.envAt k g st.data).base 11 + BitVec.ofNat 64 (8 + j)) = some (Sym.byteOf (BitVec.ofNat 64 18446744073709551615) j)
        rw [hb11, hlab _ m2 (8 + j) (by dsimp only; omega)]
        exact w4
  · -- the labels
    rw [hlb] at hp
    have hlabs : ∀ p ∈ labels2, ∃ n, (entry.regions (gE c) ++ labRs)[p.2]? = some ((Kraken.label! p.1).toBitVec, n) := by
      intro p hp
      rw [show labels2 = [(gotLabel "malloc", 5), (gotLabel "calloc", 6), (gotLabel "free", 7), (gotLabel "memcpy", 8), (gotLabel "bcmp", 9), (anon15, 10), (lcpi0, 11)] from by decide +kernel] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    obtain ⟨n, hn⟩ := hlabs p hp
    exact base hn
  · -- the alignment
    rw [hbd] at hq
    have hmask : ∀ x : BitVec 64, x.toNat % 16 = 0 → (BinOp.apply .and .W64 x (BitVec.ofNat 64 15)).toNat < 1 := fun x hx ↦ by
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
      rw [show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hx]
      decide
    have hfr : ∀ o : Nat, o < 2 ^ 64 → (8 + o) % 16 = 0 → ((alignFactAt 0 o 16).1.eval (B.envAt k g st.data)).toNat < (alignFactAt 0 o 16).2 := fun o ho h16 ↦ by
      refine hmask ((B.envAt k g st.data).base 0 + BitVec.ofInt 64 (o : Int)) ?_
      rw [hb0, BitVec.ofInt_natCast, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2 ^ 64), Nat.add_mod, hbase16, Nat.add_mod_mod]
      exact h16
    rcases List.mem_append.mp (show q ∈ [120, 472, 824, 1464, 1480, 1496, 2232].map (alignFactAt 0 · 16) ++ [alignFact 11 16] from hq) with hq | hq
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hq
      have ho' : ∀ o ∈ [120, 472, 824, 1464, 1480, 1496, 2232], o < 2 ^ 64 ∧ (8 + o) % 16 = 0 := by decide
      exact hfr o (ho' o ho).1 (ho' o ho).2
    · rw [List.mem_singleton.mp hq]
      refine hmask ((B.envAt k g st.data).base 11 + BitVec.ofInt 64 0) ?_
      rw [hb11, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact hl.align
  · -- the frame
    refine hoff a (fun h ↦ ha (.inr (.inl (.inl h)))) fun h ↦ ha (.inl ?_)
    have hnw : c.fr.base.toNat + (frameSize + 8) ≤ 2 ^ 64 := he.ok.frame_clean.1
    rw [hdr]
    refine ⟨(0, 0, frameSize), List.mem_singleton_self _, c.fr.base, frameSize + 8, ?_, ?_, ?_⟩
    · show (B.regions g)[0]? = _
      rw [hreg]
      rfl
    all_goals
      have h := (inRange_iff (by omega)).1 h
      dsimp only
      omega

end

end ProverX64V3Clmul.Runtime.Witness.Joint
