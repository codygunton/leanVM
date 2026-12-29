module

public import ProverX64V3Clmul.Execute.ExecOnce.PostKit
public import ProverX64V3Clmul.Execute.ExecOnce.Steps5
import ProverAsm.Transcript.X64Tier.SampleVec.Head
import ProverAsm.Runtime.DispatchRt
import ProverAsm.Runtime.Ranges
import ProverX64V3Clmul.Hints.Words
import ProverX64V3Clmul.Execute.ExecOnce.Below
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): the dispatch's end at the cut `post` (381)

The walks from 381 on start at `post` (`Cuts4`), which has the entry's regions, the two label regions (`FastMap::default()`'s template, `.LCPI475_0`), `tlsC`'s frame
words and the frame's alignment. `post_at` is that cut, with the ghosts `postG g`: `tlsC`'s `g`, the two labels' addresses at 52 and 156. It asks of the dispatch:

- the frame from `48` on, RBX, RBP and R13 are as at 244 (`tlsWords_tsub`: a word's value is the same term in both cuts);
- all other memory off the stack that was not heap at the entry has not changed.

`EoLabRo` is what the entry's statics say of the two label regions.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Execute.SegRun (Fr)

@[expose] public section

/-- The label regions past the dispatch. -/
def labRs [Kraken.Labels] : List (BitVec 64 × Nat) := [(addrOf anon15, 32), (addrOf lcpi0, 16)]

/-- `.LCPI475_0`'s bytes: `(0, -1)`. -/
def insertPoolBytes : List UInt8 := List.replicate 8 0 ++ List.replicate 8 0xff

/-- **The two label regions at the entry**: areas, apart from the result and the `Vec`; the empty `RawTable`; the
constant `(0, -1)`, 16-aligned. -/
structure EoLabRo [Kraken.Labels] (c : Call) : Prop extends EoLabs c where
  res : ∀ r ∈ labRs, Apart c.res 296 r.1 r.2
  vec : ∀ r ∈ labRs, Apart c.vec 24 r.1 r.2
  tmpl : WordAt c.m0.dmem (addrOf anon15) 8 (addrOf anon14).toNat ∧ ∀ i < 3, WordAt c.m0.dmem (addrOf anon15 + BitVec.ofNat 64 (8 * (i + 1))) 8 0
  pool : BytesAt c.m0.dmem (addrOf lcpi0) insertPoolBytes
  align : (addrOf lcpi0).toNat % 16 = 0

/-- **The ghosts at 381**: `tlsC`'s, the labels' addresses at 52 and 156. -/
def postG [Kraken.Labels] (g : Nat → BitVec 64) (j : Nat) : BitVec 64 :=
  if j = 52 then addrOf anon15 else if j = 156 then addrOf lcpi0 else g j

/-- `postG`'s new ghosts, as an edge's. -/
def postσ : List (Nat × Sym) := [(52, .label anon15), (156, .label lcpi0)]

end

public section

theorem tlsWords_tsub :
    (tlsWords.all fun w ↦ decide (tsub postσ [] tlsC.toCut post.toCut w.v = some w.v)) = true := by
  decide +kernel

theorem tlsWords_cases : ∀ w ∈ tlsWords, w ∈ gotWs ∨ (w.r = 0 ∧ 48 ≤ w.off ∧ w.off + w.n ≤ 2904) := by
  decide +kernel

section
variable [Kraken.Labels] {c : Call}

theorem postG_of (g : Nat → BitVec 64) {j : Nat} (h1 : j ≠ 52) (h2 : j ≠ 156) : postG g j = g j := by
  unfold postG
  rw [ite_eq_right h1, ite_eq_right h2]

theorem postG_ok (g : Nat → BitVec 64) (E : Env) (hE : E.vars = g) (j : Nat) :
    postG g j = (sv postσ j).eval E := by
  by_cases h1 : j = 52
  · subst h1; rfl
  by_cases h2 : j = 156
  · subst h2; rfl
  have hl : postσ.lookup j = none := List.lookup_eq_none_iff.mpr fun q hq ↦ by
    have hq1 : q.1 = 52 ∨ q.1 = 156 := by
      rcases List.mem_cons.mp hq with rfl | hq
      · exact .inl rfl
      · exact .inr (by rw [List.mem_singleton.mp hq])
    simp only [bne_iff_ne, ne_eq]
    omega
  rw [postG_of g h1 h2, sv, hl, ← hE]
  rfl

omit [Kraken.Labels] in
/-- The byte `i` of a word. -/
theorem byte_of_word {d : DataMem} {a v : BitVec 64} (h : WordAt d a 8 v.toNat) {i : Nat} (hi : i < 8) :
    d.get? (a + BitVec.ofNat 64 i) = some (Sym.byteOf v i) := by
  rw [ProverAsm.Transcript.X64Tier.SampleVec.get?_of_wordAt h hi, ProverX64V3Clmul.Hints.byteOf_eq']

/-- **The label regions' words at the entry.** -/
theorem EoLabRo.words (hl : EoLabRo c) {i : Nat} (hi : i < 8) :
    c.m0.dmem.get? (addrOf anon15 + BitVec.ofNat 64 i) = some (Sym.byteOf (addrOf anon14) i) ∧
      (∀ j < 3, c.m0.dmem.get? (addrOf anon15 + BitVec.ofNat 64 (8 * (j + 1) + i)) = some (Sym.byteOf 0#64 i)) ∧
      c.m0.dmem.get? (addrOf lcpi0 + BitVec.ofNat 64 i) = some (Sym.byteOf 0#64 i) ∧
      c.m0.dmem.get? (addrOf lcpi0 + BitVec.ofNat 64 (8 + i)) =
        some (Sym.byteOf (BitVec.ofNat 64 18446744073709551615) i) := by
  have h0 : ∀ i < 8, insertPoolBytes[i]? = some (Sym.byteOf 0#64 i) := by decide +kernel
  have h8 : ∀ i < 8, insertPoolBytes[8 + i]? = some (Sym.byteOf (BitVec.ofNat 64 18446744073709551615) i) := by
    decide +kernel
  have hb : ∀ j < 16, c.m0.dmem.get? (addrOf lcpi0 + BitVec.ofNat 64 j) = insertPoolBytes[j]? := fun j hj ↦ by
    have hj' : j < insertPoolBytes.length := hj
    rw [hl.pool j hj', List.getElem?_eq_getElem hj']
  refine ⟨byte_of_word (v := addrOf anon14) hl.tmpl.1 hi, fun j hj ↦ ?_, (hb i (by omega)).trans (h0 i hi),
    (hb (8 + i) (by omega)).trans (h8 i hi)⟩
  rw [← addr_add]
  exact byte_of_word (v := 0#64) (hl.tmpl.2 j hj) hi

end

variable [Host] {k : Nat} {c : Call}

/-- **The dispatch's end at `post`** (381), from `tlsC` at the head: the ghosts `postG g`, `P'` the caller's facts. `hoff`: what was not heap at the entry has not changed off
the stack. -/
theorem post_at (he : Entry c) (hl : EoLabRo c) {P P' : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : AtC k c tlsC P g st) (hpc : st'.pc = Host.addrOf (k + 381)) (hrsp : rspOf st'.data = c.fr.base + 8#64)
    (hrg : ∀ x ∈ ([.rbx, .rbp, .r13] : List Reg64), reg st'.data x = reg st.data x) (hk : c.fr.Keeps st'.data)
    (hfr : ∀ o, 48 ≤ o → o < frameSize + 8 → st'.data.dmem.get? (c.fr.base + BitVec.ofNat 64 o) = st.data.dmem.get? (c.fr.base + BitVec.ofNat 64 o))
    (hoff : ∀ q, ¬ c.fr.Heapish q → ¬ scratchRet c.m0 (c.S + frameSize) q → st'.data.dmem.get? q = st.data.dmem.get? q) {σg : RtState}
    (hgot : GotSlots σg st'.data.dmem) (hP : P' (postG g) st'.data) : AtD k c (fun _ ↦ False) post P' (postG g) st' := by
  have h17 : g 17 = c.fr.base := hA.fixed.base_eq.trans rfl
  have hbase16 : c.fr.base.toNat % 16 = 8 := by
    have h1 := he.ok.rsp_toNat.1
    have h2 : c.fr.base.toNat = (rspOf c.m0).toNat - frameSize := he.ok.rsp_toNat.2.2.2
    have h3 := he.align
    have hF : frameSize = 2896 := rfl
    have hS : frameSize ≤ (rspOf c.m0).toNat := Nat.le_trans (Nat.le_add_left _ _) h1
    rw [hF] at h2 hS
    clear h1
    omega
  -- the regions
  have hidx : ∀ p ∈ baseRs, p.1 ≠ 52 ∧ p.1 ≠ 156 := by decide
  have hlt : ∀ r < 10, (post.regions (postG g))[r]? = (tlsC.regions g)[r]? := fun r hr ↦ by
    have hr' : r < baseRs.length := hr
    rw [Cut.regions_get, Cut.regions_get, show post.rs = baseRs ++ [(52, 32), (156, 16)] from rfl,
      show tlsC.rs = baseRs from rfl, List.getElem?_append_left hr', List.getElem?_eq_getElem hr']
    have hp := hidx _ (List.getElem_mem hr')
    simp only [Option.map_some, postG_of g hp.1 hp.2]
  have h10 : (post.regions (postG g))[10]? = some (addrOf anon15, 32) := by
    rw [Cut.regions_get]
    rfl
  have h11 : (post.regions (postG g))[11]? = some (addrOf lcpi0, 16) := by
    rw [Cut.regions_get]
    rfl
  have hreg : ∀ r b n, (post.regions (postG g))[r]? = some (b, n) →
      (r < 10 ∧ (tlsC.regions g)[r]? = some (b, n)) ∨ ((r = 10 ∨ r = 11) ∧ (b, n) ∈ labRs) := fun r b n hr ↦ by
    by_cases h1 : r < 10
    · exact .inl ⟨h1, by rw [← hlt r h1]; exact hr⟩
    by_cases h2 : r = 10
    · subst h2
      rw [h10] at hr
      exact .inr ⟨.inl rfl, by rw [← Option.some.inj hr]; exact List.mem_cons_self⟩
    by_cases h3 : r = 11
    · subst h3
      rw [h11] at hr
      exact .inr ⟨.inr rfl, by rw [← Option.some.inj hr]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩
    · rw [Cut.regions_get, List.getElem?_eq_none (show post.rs.length ≤ r by show 12 ≤ r; omega)] at hr
      exact nomatch (show (none : Option (BitVec 64 × Nat)) = some (b, n) from hr)
  have harea : ∀ r ∈ labRs, c.fr.Area r.1 r.2 := fun r hr ↦ by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hl.table
    · rw [List.mem_singleton.mp hr]
      exact hl.lcpi
  -- the bases
  have hbs : ∀ r < 10, (post.envAt k (postG g) st'.data).base r = (tlsC.envAt k g st.data).base r := fun r hr ↦ by
    show (((post.regions (postG g))[r]?).map (·.1)).getD 0 = (((tlsC.regions g)[r]?).map (·.1)).getD 0
    rw [hlt r hr]
  have hb0' : (tlsC.envAt k g st.data).base 0 = c.fr.base :=
    (Env.base_eq (env_region0 (B := tlsC) (more := []) rfl g st.data)).trans h17
  have hb0 : (post.envAt k (postG g) st'.data).base 0 = c.fr.base := (hbs 0 (by decide)).trans hb0'
  have hb10 : (post.envAt k (postG g) st'.data).base 10 = addrOf anon15 := Env.base_eq h10
  have hb11 : (post.envAt k (postG g) st'.data).base 11 = addrOf lcpi0 := Env.base_eq h11
  have hlabs : ∀ p ∈ baseLabels,
      (post.envAt k (postG g) st'.data).base p.2 = (Kraken.label! p.1).toBitVec := fun p hp ↦ by
    have h1 : ∀ p ∈ baseLabels, p.2 < 10 ∧ tlsC.labels.lookup p.1 = some p.2 := by decide +kernel
    rw [hbs _ (h1 p hp).1]
    exact hA.m.labels _ _ (h1 p hp).2
  -- a word's value is the same in both cuts
  have hev : ∀ w ∈ tlsWords,
      w.v.eval (post.envAt k (postG g) st'.data) = w.v.eval (tlsC.envAt k g st.data) := fun w hw ↦
    tsub_eval (σ := postσ) (ex := []) (A := tlsC.toCut) (B := post.toCut) (g := g)
      (d := st.data) (g' := postG g) (d' := st'.data) (fun j _ ↦ postG_ok g _ rfl j)
      (of_decide_eq_true (List.all_eq_true.mp tlsWords_tsub w hw))
  -- the label regions' bytes, as at the entry
  have hlab : ∀ r ∈ labRs, ∀ i < r.2, st'.data.dmem.get? (r.1 + BitVec.ofNat 64 i) =
      c.m0.dmem.get? (r.1 + BitVec.ofNat 64 i) := fun r hr i hi ↦ by
    have ha := harea r hr
    have hcl := he.ok.clean_of_area ha
    refine (hoff _ (fun hc ↦ Fr.heapish_not_clean hc hcl hi rfl) fun hs ↦ ?_).trans (area_same he (more := []) rfl rfl hA ha hi)
    have h1 := ha.2.2.1
    obtain ⟨n1, n2, -⟩ := he.ok.rsp_toNat
    exact ProverAsm.Runtime.not_both_of_apart h1 (below_nw n1 n2) hcl.1 hs (ProverAsm.Runtime.inRange_add hi)
  -- the frame's words are the head's
  have hfw : ∀ w ∈ tlsWords, w.r = 0 → 48 ≤ w.off → w.off + w.n ≤ 2904 → ∀ j < w.n,
      st'.data.dmem.get? (c.fr.base + BitVec.ofNat 64 (w.off + j)) =
        some (Sym.byteOf (w.v.eval (tlsC.envAt k g st.data)) j) := fun w hw h0 h1 h2 j hj ↦ by
    have hk := hA.m.known w hw j hj
    rw [h0, hb0'] at hk
    rw [hfr _ (by omega) (by show _ < 2896 + 8; omega)]
    exact hk
  have hdirty : ∀ a, InLim (tlsC.envAt k g st.data) tlsC.dirty a → InLim (post.envAt k (postG g) st'.data) post.dirty a := fun a ⟨q, hq, b, sz, hb, h1⟩ ↦ by
    rw [show tlsC.dirty = lim0 from rfl, lim0, List.mem_singleton] at hq
    subst hq
    rw [env_region0 (B := tlsC) (more := []) rfl] at hb
    refine ⟨(0, 0, frameSize), List.mem_singleton_self _, b, sz, ?_, h1⟩
    rw [← hb, env_region0 (B := post) (more := [(52, 32), (156, 16)]) rfl, postG_of g (j := 17) (by decide) (by decide)]
  have hframe : SameOutside c.m0.dmem st'.data.dmem fun a ↦ InLim (post.envAt k (postG g) st'.data) post.dirty a ∨ (heap c (postG g) a ∨ False) ∨ c.fr.Out a ∨ Unm c.m0 a := by
    intro a ha
    have h1 : st.data.dmem.get? a = c.m0.dmem.get? a := hA.frame a fun hx ↦ ha (hx.imp (hdirty a) fun hx ↦ hx.imp_left .inl)
    by_cases hs : scratchRet c.m0 (c.S + frameSize) a
    · obtain ⟨n1, n2, n3, n4⟩ := he.ok.rsp_toNat
      have n1 : c.S + frameSize ≤ (rspOf c.m0).toNat := n1
      have n3 : (rspOf c.m0 - BitVec.ofNat 64 (c.S + frameSize)).toNat = (rspOf c.m0).toNat - (c.S + frameSize) := n3
      have n4 : c.fr.base.toNat = (rspOf c.m0).toNat - frameSize := n4
      have hF : frameSize = 2896 := rfl
      have hs' := hs
      rw [hF] at n1 n3 n4
      have hs' := (below_iff (n := c.S + 2896) (k := 8) n1 n2).1 hs'
      by_cases h2 : a.toNat < c.fr.base.toNat
      · refine absurd (.inr (.inr (.inl (.inr ?_)))) ha
        show InRange (rspOf c.m0 - BitVec.ofNat 64 (c.S + 2896)) c.S a
        exact below_part n1 hs'.1 (by omega)
      · obtain ⟨o, ho, rfl⟩ : ∃ o < frameSize + 8, a = c.fr.base + BitVec.ofNat 64 o := by
          refine ProverX64V3Clmul.Execute.SegRun.inRange_addr ?_
          rw [inRange_iff (by omega)]
          omega
        have e : (c.fr.base + BitVec.ofNat 64 o).toNat = c.fr.base.toNat + o := toNat_add_ofNat _ _ (by omega)
        by_cases h3 : o < frameSize
        · refine absurd (.inl ⟨(0, 0, frameSize), List.mem_singleton_self _, c.fr.base, frameSize + 8, ?_, ?_, ?_⟩) ha
          · rw [env_region0 (B := post) (more := [(52, 32), (156, 16)]) rfl, postG_of g (j := 17) (by decide) (by decide), h17]
          · dsimp only
            omega
          · dsimp only
            omega
        · exact (hfr o (by omega) ho).trans h1
    · exact (hoff a (fun hx ↦ ha (.inr (.inl (.inl hx)))) hs).trans h1
  have houter : ∀ r b n, (post.regions (postG g))[r]? = some (b, n) → ∀ i < n,
      ¬ c.fr.Out (b + BitVec.ofNat 64 i) := fun r b n hr i hi ↦ by
    rcases hreg r b n hr with ⟨-, h1⟩ | ⟨-, h1⟩
    · exact hA.outer r b n h1 List.not_mem_nil i hi
    · exact (he.ok.clean_of_area (harea _ h1)).2.2 i hi
  refine
    { pc := hpc
      fixed := Fixed.of_low hA.fixed fun j hj ↦ postG_of g (by omega) (by omega)
      wf := ⟨fun r b n hr ↦ ?_, fun r b n hr i hi ↦ ?_, fun r r' b b' n n' hro hne hr hr' ↦ ?_⟩
      m := Cut2.match_of (fun p hp ↦ ?_) (fun w hw j hj ↦ ?_) (fun p hp ↦ ?_)
        (fun p hp ↦ absurd hp List.not_mem_nil) (fun p hp ↦ absurd hp List.not_mem_nil) (fun q hq ↦ ?_)
      kept := hk
      frame := hframe
      outer := fun r b n hr _ i hi ↦ houter r b n hr i hi
      born := fun r hr ↦ absurd hr List.not_mem_nil
      p := hP }
  · -- no region wraps
    rcases hreg r b n hr with ⟨-, h1⟩ | ⟨-, h1⟩
    · exact hA.wf.noWrap r b n h1
    · exact (harea _ h1).2.1
  · -- every region is mapped
    rcases hreg r b n hr with ⟨-, h1⟩ | ⟨-, h1⟩
    · exact (p1_clean he (B := tlsC) rfl rfl hA h1).mapped hk i hi
    · exact (harea _ h1).mapped hk i hi
  · -- the writable regions are apart from the others
    have hro' : r ∉ ro2 := hro
    rcases hreg r b n hr with ⟨hr1, h1⟩ | ⟨hr1, -⟩
    · rcases hreg r' b' n' hr' with ⟨-, h2⟩ | ⟨-, h2⟩
      · exact hA.wf.disjointOf r r' b b' n n' (fun hm ↦ hro' (List.mem_append_left _ hm)) hne h1 h2
      · have hcs : ∀ r < 10, r ∉ ro2 → r = 0 ∨ r = 1 ∨ r = 4 := by decide
        rw [Cut.regions_get] at h1
        rcases hcs r hr1 hro' with rfl | rfl | rfl
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (g 17, frameSize + 8) = some (b, n) from h1))
          rw [h17]
          exact he.ok.area_frame (harea _ h2)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (g Reg64.rdi.idx, 296) = some (b, n) from h1))
          rw [hA.fixed.regs .rdi]
          exact hl.res _ h2
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (show some (g Reg64.r9.idx, 24) = some (b, n) from h1))
          rw [hA.fixed.regs .r9]
          exact hl.vec _ h2
    · refine absurd (?_ : r ∈ ro2) hro'
      rcases hr1 with rfl | rfl <;> decide
  · -- the registers
    have hp' : p = (.rsp, .ptr 0 8) ∨ p = (.rbx, .var 49) ∨ p = (.rbp, .var 43) ∨ p = (.r13, nS) := by
      have hp0 : p ∈ [(Reg64.rsp, Sym.ptr 0 8), (.rbx, .var 49), (.rbp, .var 43), (.r13, nS)] := hp
      simpa only [List.mem_cons, List.not_mem_nil, or_false] using hp0
    rcases hp' with rfl | rfl | rfl | rfl
    · show rspOf st'.data = (post.envAt k (postG g) st'.data).base 0 + BitVec.ofInt 64 8
      rw [hb0, hrsp]
      rfl
    · exact (hrg .rbx (by simp)).trans
        ((hA.m.regs .rbx (.var 49) rfl).trans (postG_of g (j := 49) (by decide) (by decide)).symm)
    · exact (hrg .rbp (by simp)).trans
        ((hA.m.regs .rbp (.var 43) rfl).trans (postG_of g (j := 43) (by decide) (by decide)).symm)
    · exact (hrg .r13 (by simp)).trans ((hA.m.regs .r13 nS rfl).trans (postG_of g (j := 31) (by decide) (by decide)).symm)
  · -- the words
    rcases List.mem_append.mp (show w ∈ tlsWords ++ anonWords from hw) with hw | hw
    · rcases tlsWords_cases w hw with hgw | ⟨h0, h1, h2⟩
      · -- the GOT slots
        have hgw' : ∃ l ∈ gotSyms, ∃ r, (gotLabel l, r) ∈ baseLabels ∧ w = ⟨r, 0, 8, .label l⟩ := by
          rw [show gotWs = [⟨5, 0, 8, .label "malloc"⟩, ⟨6, 0, 8, .label "calloc"⟩, ⟨7, 0, 8, .label "free"⟩,
            ⟨8, 0, 8, .label "memcpy"⟩, ⟨9, 0, 8, .label "bcmp"⟩] from by decide +kernel] at hgw
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hgw
          rcases hgw with rfl | rfl | rfl | rfl | rfl
          · exact ⟨"malloc", by decide, 5, by decide, rfl⟩
          · exact ⟨"calloc", by decide, 6, by decide, rfl⟩
          · exact ⟨"free", by decide, 7, by decide, rfl⟩
          · exact ⟨"memcpy", by decide, 8, by decide, rfl⟩
          · exact ⟨"bcmp", by decide, 9, by decide, rfl⟩
        obtain ⟨l, hls, r, hr, rfl⟩ := hgw'
        have hrs' : ∀ l ∈ gotSyms, l ∈ runtimeSyms := by decide
        have hb : (post.envAt k (postG g) st'.data).base r = gotAddr l := hlabs (gotLabel l, r) hr
        show st'.data.dmem.get? ((post.envAt k (postG g) st'.data).base r + BitVec.ofNat 64 (0 + j)) =
          some (Sym.byteOf (Kraken.label! l).toBitVec j)
        rw [hb, Nat.zero_add]
        exact byte_of_word (hgot.1 l (hrs' l hls)).1 hj
      · show st'.data.dmem.get? ((post.envAt k (postG g) st'.data).base w.r + BitVec.ofNat 64 (w.off + j)) =
          some (Sym.byteOf (w.v.eval (post.envAt k (postG g) st'.data)) j)
        rw [hev w hw, h0, hb0]
        exact hfw w hw h0 h1 h2 j hj
    · -- the label regions
      have hw' : w = ⟨10, 0, 8, .label anon14⟩ ∨ w = ⟨10, 8, 8, .lit 0⟩ ∨ w = ⟨10, 16, 8, .lit 0⟩ ∨
          w = ⟨10, 24, 8, .lit 0⟩ ∨ w = ⟨11, 0, 8, .lit 0⟩ ∨ w = ⟨11, 8, 8, .lit 18446744073709551615⟩ := by
        rw [anonWords] at hw
        simpa only [List.mem_cons, List.not_mem_nil, or_false] using hw
      have m1 : (addrOf anon15, 32) ∈ labRs := List.mem_cons_self
      have m2 : (addrOf lcpi0, 16) ∈ labRs := List.mem_cons_of_mem _ List.mem_cons_self
      have t1 : ∀ o < 32, st'.data.dmem.get? (addrOf anon15 + BitVec.ofNat 64 o) =
          c.m0.dmem.get? (addrOf anon15 + BitVec.ofNat 64 o) := hlab _ m1
      have t2 : ∀ o < 16, st'.data.dmem.get? (addrOf lcpi0 + BitVec.ofNat 64 o) =
          c.m0.dmem.get? (addrOf lcpi0 + BitVec.ofNat 64 o) := hlab _ m2
      rcases hw' with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        have hj8 : j < 8 := hj
        obtain ⟨w1, w2, w3, w4⟩ := hl.words hj8
      · show st'.data.dmem.get? ((post.envAt k (postG g) st'.data).base 10 + BitVec.ofNat 64 (0 + j)) =
          some (Sym.byteOf (addrOf anon14) j)
        rw [hb10, Nat.zero_add, t1 j (by omega)]
        exact w1
      · show st'.data.dmem.get? ((post.envAt k (postG g) st'.data).base 10 + BitVec.ofNat 64 (8 + j)) =
          some (Sym.byteOf 0#64 j)
        rw [hb10, t1 (8 + j) (by omega)]
        exact w2 0 (by decide)
      · show st'.data.dmem.get? ((post.envAt k (postG g) st'.data).base 10 + BitVec.ofNat 64 (16 + j)) =
          some (Sym.byteOf 0#64 j)
        rw [hb10, t1 (16 + j) (by omega)]
        exact w2 1 (by decide)
      · show st'.data.dmem.get? ((post.envAt k (postG g) st'.data).base 10 + BitVec.ofNat 64 (24 + j)) =
          some (Sym.byteOf 0#64 j)
        rw [hb10, t1 (24 + j) (by omega)]
        exact w2 2 (by decide)
      · show st'.data.dmem.get? ((post.envAt k (postG g) st'.data).base 11 + BitVec.ofNat 64 (0 + j)) =
          some (Sym.byteOf 0#64 j)
        rw [hb11, Nat.zero_add, t2 j (by omega)]
        exact w3
      · show st'.data.dmem.get? ((post.envAt k (postG g) st'.data).base 11 + BitVec.ofNat 64 (8 + j)) =
          some (Sym.byteOf (BitVec.ofNat 64 18446744073709551615) j)
        rw [hb11, t2 (8 + j) (by omega)]
        exact w4
  · -- the labels
    rcases List.mem_append.mp (show p ∈ baseLabels ++ [(anon15, 10), (lcpi0, 11)] from hp) with hp | hp
    · exact hlabs p hp
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact hb10
      · rw [List.mem_singleton.mp hp]
        exact hb11
  · -- the alignment
    have hmask : ∀ x : BitVec 64, x.toNat % 16 = 0 →
        (BinOp.apply .and .W64 x (BitVec.ofNat 64 15)).toNat < 1 := fun x hx ↦ by
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
      rw [show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hx]
      decide
    have hfr : ∀ o : Nat, o < 2 ^ 64 → (8 + o) % 16 = 0 →
        ((alignFactAt 0 o 16).1.eval (post.envAt k (postG g) st'.data)).toNat < (alignFactAt 0 o 16).2 :=
      fun o ho h16 ↦ by
        refine hmask ((post.envAt k (postG g) st'.data).base 0 + BitVec.ofInt 64 (o : Int)) ?_
        rw [hb0, BitVec.ofInt_natCast, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho,
          Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2 ^ 64), Nat.add_mod, hbase16, Nat.add_mod_mod]
        exact h16
    rcases List.mem_append.mp
        (show q ∈ [120, 472, 824, 1464, 1480, 1496, 2232].map (alignFactAt 0 · 16) ++ [alignFact 11 16] from hq)
      with hq | hq
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hq
      have ho' : ∀ o ∈ [120, 472, 824, 1464, 1480, 1496, 2232], o < 2 ^ 64 ∧ (8 + o) % 16 = 0 := by decide
      exact hfr o (ho' o ho).1 (ho' o ho).2
    · rw [List.mem_singleton.mp hq]
      refine hmask ((post.envAt k (postG g) st'.data).base 11 + BitVec.ofInt 64 0) ?_
      rw [hb11, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact hl.align

#guard_axioms post_at

end

end ProverX64V3Clmul.Execute.ExecOnce
