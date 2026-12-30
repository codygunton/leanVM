module

public import ProverX64V3Clmul.Execute.ExecOnce.LoopStr
import ProverX64V3Clmul.Execute.ExecOnce.Steps4
import ProverAsm.Runtime.DispatchRt
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): a new name (612 on), the cuts on its way and the witness's first entry

- `NewG`: the ghosts of a name on its way into the map: all but the buffers' (56 to 65) as at the name's start;
- `AtNew`: a cut on that way, with the streams' state;
- `AtNew.edge`: a leaf that writes the frame alone, between two such cuts;
- `fresh_wit`: the window on a witness entry; `AtSrch`: the search at an entry, or without entries;
- `frame_known`: a word of the frame the cut knows, after a leaf that does not write it;
- `RhOk`, `InArea`: what `reserve_rehash` asks of its constant pool and of the names' bytes.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr BlocksLive NotOwned stackRegion LiveSwap)
open ProverX64V3Clmul.Execute.SegRun (Fr)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob (strFoldHash)

@[expose] public section

/-- **A new name's ghosts**, `g1` those at the name's start. -/
structure NewG (g1 : Nat → BitVec 64) (e p : BitVec 64) (s : String) (v : Nat) (g : Nat → BitVec 64) : Prop where
  keep : ∀ i < 91, i < 56 ∨ 65 < i → g i = g1 i
  fin : g 120 = g1 120
  len : g 94 = BitVec.ofNat 64 s.utf8ByteSize
  ptr : g 96 = p
  hash : g 99 = BitVec.ofNat 64 (strFoldHash s)
  next : g 121 = e + BitVec.ofNat 64 24
  cnt : g 123 = BitVec.ofNat 64 v

/-- **At a cut `B` of a new name's way**, the buffers `h` with the streams `ss` and the pops `ps`. -/
structure AtNew [Host] (k : Nat) (c : Call) (D : BitVec 64 → Prop) (B : Cut2) (g0 g1 : Nat → BitVec 64)
    (bl0 : List Region) (M0 : DataMem → Prop) (e p : BitVec 64) (s : String) (v : Nat) (h : StrHdr) (ss : List StrE)
    (ps : List Nat) (g : Nat → BitVec 64) (st : MachineState) : Prop where
  new : NewG g1 e p s v g
  str : StrG h ss.length g
  at' : AtD k c D B (PAft c g0 (h.blocks ++ bl0) (StrM c M0 h ss ps)) g st

/-- **The search in the witness**: no entry (687), or at entry `i` (625), none before it named `s`. -/
def AtSrch [Host] (k : Nat) (c : Call) (D : BitVec 64 → Prop) (g0 g1 : Nat → BitVec 64)
    (bl0 : List Region) (M0 : DataMem → Prop) (e p : BitVec 64) (s : String) (v : Nat) (h : StrHdr) (ss : List StrE)
    (ps : List Nat) (st : MachineState) : Prop :=
  (s ∉ c.names ∧ ∃ g, AtNew k c D c687 g0 g1 bl0 M0 e p s v h ss ps g st) ∨
  ∃ i < c.n, (∀ j < i, c.names[j]? ≠ some s) ∧ ∃ g, g 135 = c.entryAt i ∧
    g 136 = BitVec.ofNat 64 (48 * (c.n - i)) ∧ AtNew k c D c625 g0 g1 bl0 M0 e p s v h ss ps g st

/-- **The names' `reserve_rehash`'s pool**, read-only, its bytes in what the loop keeps. -/
structure RhOk [Kraken.Labels] (c : Call) (M0 : DataMem → Prop) : Prop where
  area : c.fr.Area (addrOf ".LCPI273_0") 16
  al : (addrOf ".LCPI273_0").toNat % 16 = 0
  bytes : ∀ d, M0 d → BytesAt d (addrOf ".LCPI273_0") (List.replicate 16 HashTable.ctrlDeleted)
  hole : HoleUnmapped c.m0.dmem

/-- A byte of an area of the entry. -/
def InArea (c : Call) (a : BitVec 64) : Prop := ∃ (b : BitVec 64) (n : Nat), c.fr.Area b n ∧ InRange b n a

/-- A byte of a name: of an area of the entry, in the program. -/
def NameByte (c : Call) (a : BitVec 64) : Prop := InArea c a ∧ ProgIn c a

end

public section

theorem NewG.of {g1 g g' : Nat → BitVec 64} {e p : BitVec 64} {s : String} {v : Nat} (h : NewG g1 e p s v g)
    (hk : ∀ i < 124, i < 56 ∨ 65 < i → g' i = g i) : NewG g1 e p s v g' :=
  ⟨fun i hi h' ↦ (hk i (by omega) h').trans (h.keep i hi h'), (hk 120 (by decide) (by decide)).trans h.fin,
    (hk 94 (by decide) (by decide)).trans h.len, (hk 96 (by decide) (by decide)).trans h.ptr,
    (hk 99 (by decide) (by decide)).trans h.hash, (hk 121 (by decide) (by decide)).trans h.next,
    (hk 123 (by decide) (by decide)).trans h.cnt⟩

theorem NamG.new {g1 g : Nat → BitVec 64} {e p : BitVec 64} {s : String} {v : Nat} (h : NamG g1 e p s v g) :
    NewG g1 e p s v g :=
  ⟨fun i hi _ ↦ h.gh.keep i hi, h.gh.fin, h.gh.len, h.gh.ptr, h.hash, h.next, h.cnt⟩

theorem StrG.of {h : StrHdr} {n : Nat} {g g' : Nat → BitVec 64} (hG : StrG h n g)
    (hk : ∀ i, 56 ≤ i → i ≤ 65 → g' i = g i) :
    StrG h n g' :=
  ⟨(hk 56 (by decide) (by decide)).trans hG.g56, (hk 57 (by decide) (by decide)).trans hG.g57,
    (hk 58 (by decide) (by decide)).trans hG.g58, (hk 59 (by decide) (by decide)).trans hG.g59,
    (hk 60 (by decide) (by decide)).trans hG.g60, (hk 61 (by decide) (by decide)).trans hG.g61,
    (hk 62 (by decide) (by decide)).trans hG.g62, (hk 63 (by decide) (by decide)).trans hG.g63,
    (hk 64 (by decide) (by decide)).trans hG.g64, (hk 65 (by decide) (by decide)).trans hG.g65⟩

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {bl bl0 : List Region} {M0 : DataMem → Prop}
  {g0 g1 g : Nat → BitVec 64} {st st' : MachineState} {e p : BitVec 64} {s : String} {v : Nat} {h : StrHdr}
  {ss : List StrE} {ps : List Nat} {tm : String → Option Nat}

/-- **A leaf that writes the frame alone** on a new name's way. -/
theorem AtNew.edge (he : Entry c) (hS : StrA c bl0 M0 h ss ps tm) {A B : Cut2} {mA mB : List (Nat × Nat)}
    (hrsA : A.rs = rs2 ++ mA) (hrsB : B.rs = rs2 ++ mB) (hdA : A.dirty = lim0) (hdB : B.dirty = lim0)
    (hbA : A.bounds = frameAl) (hbB : B.bounds = frameAl) {σ : List (Nat × Sym)}
    (hσ : (σ.all fun q ↦ decide (124 ≤ q.1 ∧ q.1 ≠ 156)) = true) {S : SState}
    (hk : edgeOk2 σ A B 12 S lim0 = true) (hA : AtNew k c D A g0 g1 bl0 M0 e p s v h ss ps g st)
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hfr : c.fr.Keeps st'.data → Fresh2 c.m0 st'.data c.fr.Out B (gOf σ (A.envAt k g st.data)) 12)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2) :
    AtNew k c D B g0 g1 bl0 M0 e p s v h ss ps (gOf σ (A.envAt k g st.data)) st' := by
  have hall : ∀ q ∈ σ, 124 ≤ q.1 ∧ q.1 ≠ 156 := fun q hq ↦ of_decide_eq_true (List.all_eq_true.mp hσ q hq)
  have hlow : ∀ j < 124, gOf σ (A.envAt k g st.data) j = g j := fun j hj ↦
    gOf_below (n := 124) (fun q hq ↦ (hall q hq).1) hj
  exact ⟨hA.new.of fun i hi _ ↦ hlow i hi, hA.str.of fun i _ hi ↦ hlow i (by omega),
    edge_D he hrsA hrsB hdA hdB hbA hbB
      (List.all_eq_true.mpr fun q hq ↦ decide_eq_true (by have := hall q hq; omega)) hk hA.at' hA.at'.p hS.heldM hm hpc
      (fun _ hkm ↦ hfr hkm) hal⟩

/-- **The window on witness entry `i`** (region 12, read-only). -/
theorem fresh_wit (he : Entry c) {A B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : AtD k c D A P g st) {w i : Nat} (hi : i < c.n)
    (hrsB : B.rs = rs2 ++ [(w, 48)]) (hborn : B.born = []) (hro : B.ro = ro2 ++ [12]) {g' : Nat → BitVec 64}
    (hg : ∀ q ∈ rs2, g' q.1 = g q.1) {d : MachineData} (hkm : c.fr.Keeps d) (hw : g' w = c.entryAt i) :
    Fresh2 c.m0 d c.fr.Out B g' 12 := by
  obtain ⟨harea, hres, hvec⟩ := he.wit i hi
  have hcl := he.ok.clean_of_area harea
  have hlen : ∀ r b2 n2, (B.regions g')[r]? = some (b2, n2) → r < 13 := fun r b2 n2 h ↦ by
    by_contra hc
    rw [Cut.regions_get, hrsB, List.getElem?_eq_none (show 13 ≤ r by omega)] at h
    cases h
  have h12 : (B.regions g')[12]? = some (c.entryAt i, 48) := by
    rw [Cut.regions_get, hrsB, ← hw]
    rfl
  have ro12 : (12 : Nat) ∈ B.ro := by rw [hro]; decide
  intro r hr b2 n2 hb2
  obtain rfl : r = 12 := by have := hlen r b2 n2 hb2; omega
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (h12.symm.trans hb2))
  refine ⟨fun j hj ↦ harea.mapped hkm j hj, harea.2.1, fun r2 b3 n3 hne hb3 hor ↦ ?_, fun _ j hj ↦ hcl.2.2 j hj,
    fun h ↦ absurd h (by rw [hborn]; decide)⟩
  have h : r2 < 12 := by have := hlen r2 b3 n3 hb3; omega
  have hr2 : r2 ∉ ro2 := fun h' ↦ hor.elim (absurd ro12) fun h'' ↦ h'' (by
    rw [hro]
    exact List.mem_append_left _ h')
  have hr2' : r2 < rs2.length := h
  rw [Cut.regions_get, hrsB, List.getElem?_append_left hr2'] at hb3
  have hcs : ∀ r < 12, r ∉ ro2 → r = 0 ∨ r = 1 ∨ r = 4 := by decide
  rcases hcs r2 h hr2 with rfl | rfl | rfl
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj
      (show some (g' 17, frameSize + 8) = some (b3, n3) from hb3))
    rw [hg (17, frameSize + 8) (by decide), show g 17 = c.fr.base from hA.fixed.base_eq.trans rfl]
    exact Or.symm (he.ok.area_frame harea)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj
      (show some (g' Reg64.rdi.idx, 296) = some (b3, n3) from hb3))
    rw [hg (Reg64.rdi.idx, 296) (by decide), hA.fixed.regs .rdi]
    exact hres
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj
      (show some (g' Reg64.r9.idx, 24) = some (b3, n3) from hb3))
    rw [hg (Reg64.r9.idx, 24) (by decide), hA.fixed.regs .r9]
    exact hvec

/-- The witness's bytes. -/
theorem w48S_eval {E : Env} (h : E.vars Reg64.rcx.idx = reg c.m0 .rcx) (he : Entry c) :
    w48S.eval E = BitVec.ofNat 64 (48 * c.n) := by
  have h1 : E.vars Reg64.rcx.idx = BitVec.ofNat 64 c.n := by
    rw [h, ← he.len, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hnw := he.witNw
  unfold NoWrap at hnw
  simp only [w48S, Sym.eval, BinOp.apply, low_W64, ext_W64, h1, show shiftCount .W64 (BitVec.ofNat 64 4) = 4 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    Width.bits]
  omega

/-- The witness's length is zero. -/
theorem wit_zero {E : Env} (h : E.vars Reg64.rcx.idx = reg c.m0 .rcx) (he : Entry c) :
    (SBool.cmp .eq .W64 (.var 2) (.lit 0)).eval E = decide (c.n = 0) := by
  show (low .W64 (E.vars Reg64.rcx.idx) == low .W64 (BitVec.ofNat 64 0)) = _
  rw [low_W64, low_W64, h, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, he.len]
  rfl

/-- **Into the search**, from 612 or 781, by a leaf that writes the frame alone. -/
theorem srch_start (he : Entry c) (hS : StrA c bl0 M0 h ss ps tm) {A : Cut2} (hrsA : A.rs = rs2)
    (hdA : A.dirty = lim0) (hbA : A.bounds = frameAl) (hA : AtNew k c D A g0 g1 bl0 M0 e p s v h ss ps g st)
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data)
    (hc : (c.n = 0 ∧ edgeOk2 [] A c687 12 S lim0 = true ∧ st'.pc = Host.addrOf (k + c687.i)) ∨
      (c.n ≠ 0 ∧ edgeOk2 σW0 A c625 12 S lim0 = true ∧ st'.pc = Host.addrOf (k + c625.i))) :
    AtSrch k c D g0 g1 bl0 M0 e p s v h ss ps st' := by
  have hrsA' : A.rs = rs2 ++ [] := hrsA.trans (List.append_nil _).symm
  rcases hc with ⟨h0, hk, hpc⟩ | ⟨h0, hk, hpc⟩
  · refine .inl ⟨fun hs ↦ ?_, _, hA.edge he hS (B := c687) (mB := []) hrsA' rfl hdA rfl hbA rfl (by decide) hk hm hpc
      (fun _ ↦ fresh2_none (by decide)) fun q hq ↦ by cases hq⟩
    have : c.names.length = 0 := h0
    rw [List.length_eq_zero_iff.mp this] at hs
    cases hs
  · have hrcx : (A.envAt k g st.data).vars Reg64.rcx.idx = reg c.m0 .rcx := hA.at'.fixed.regs .rcx
    have hrdx : (A.envAt k g st.data).vars Reg64.rdx.idx = reg c.m0 .rdx := hA.at'.fixed.regs .rdx
    have h135 : gOf σW0 (A.envAt k g st.data) 135 = c.entryAt 0 :=
      (gOf_at (x := .var 3) rfl).trans (hrdx.trans (BitVec.add_zero _).symm)
    have h136 : gOf σW0 (A.envAt k g st.data) 136 = BitVec.ofNat 64 (48 * (c.n - 0)) :=
      (gOf_at (x := w48S) rfl).trans (w48S_eval hrcx he)
    exact .inr ⟨0, Nat.pos_of_ne_zero h0, fun j hj ↦ absurd hj (Nat.not_lt_zero _), _, h135, h136,
      hA.edge he hS (B := c625) (mB := [(135, 48)]) hrsA' rfl hdA rfl hbA rfl (by decide) hk hm hpc
        (fun hkm ↦ fresh_wit he (A := A) (B := c625) hA.at' (Nat.pos_of_ne_zero h0) rfl rfl rfl
          (rs2_gOf (by decide)) hkm h135)
        fun q hq ↦ by
          obtain rfl : q = (.var 135, 12, 0) := List.mem_singleton.mp hq
          exact (BitVec.add_zero _).symm⟩

/-- **A word of the frame the cut knows**, at `o`, after a leaf that writes the frame below `t ≤ o` and heap bytes. -/
theorem frame_known (he : Entry c) {A : Cut2} {more : List (Nat × Nat)} (hrs : A.rs = baseRs ++ more)
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtD k c D A P g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) {lim : List (Nat × Nat × Nat)} (hW : writesWithin S lim = true)
    {t o : Nat} (hlim : ∀ a, InLim (A.envAt k g st.data) lim a →
      (∃ j < t, a = c.fr.base + BitVec.ofNat 64 j) ∨ c.fr.Heapish a)
    (ht : t ≤ o) (ho : o + 8 ≤ frameSize) {x : Sym} (hw : (⟨0, o, 8, x⟩ : Write) ∈ A.words) :
    WordAt st'.data.dmem (c.fr.base + BitVec.ofNat 64 o) 8 (x.eval (A.envAt k g st.data)).toNat := by
  have hfn : c.fr.base.toNat + (frameSize + 8) ≤ 2 ^ 64 := he.ok.frame_clean.1
  refine wordAt_bytes (x.eval (A.envAt k g st.data)).isLt fun i hi ↦ ?_
  have h1 := hA.m.known ⟨0, o, 8, x⟩ hw i hi
  rw [show (A.envAt k g st.data).base 0 = c.fr.base from Env.base_eq (region0 hrs hA)] at h1
  rw [addr_add]
  refine (hm.sameOutside_within hA.wf hW _ fun h ↦ ?_).trans h1
  rcases hlim _ h with ⟨j, hj, e⟩ | hh
  · have := congrArg BitVec.toNat e
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
    omega
  · exact Fr.heapish_not_clean hh he.ok.frame_clean (show o + i < frameSize + 8 by omega) rfl

/-- The return address's 8 bytes. -/
theorem lim8 {A : Cut2} {more : List (Nat × Nat)} (hrs : A.rs = baseRs ++ more)
    {P : (Nat → BitVec 64) → MachineData → Prop} (hA : AtD k c D A P g st) {t : Nat} (a : BitVec 64)
    (h : InLim (A.envAt k g st.data) [(0, 0, t)] a) (_ht : t ≤ frameSize + 8) :
    ∃ j < t, a = c.fr.base + BitVec.ofNat 64 j := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  obtain rfl := List.mem_singleton.mp hq
  rw [region0 hrs hA] at hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
  dsimp only at h1 h2
  exact addr_of_range (by omega) h2

omit [Host] in
theorem InArea.off [Kraken.Labels] (he : c.fr.Ok) {a : BitVec 64} (h : InArea c a) :
    ¬ c.fr.σ.own a ∧ ¬ scratchRet c.fr.m0 (c.fr.S + c.fr.F) a ∧ ¬ c.fr.Heapish a ∧
      ¬ InRange c.fr.base (frameSize + 8) a ∧ (c.m0.dmem.get? a).isSome := by
  obtain ⟨b, n, hb, hin⟩ := h
  obtain ⟨i, hi, rfl⟩ := SegRun.inRange_addr hin
  have hcl := he.clean_of_area hb
  have hap := he.area_frame hb
  have hfn : NoWrap c.fr.base (frameSize + 8) := he.frame_clean.1
  obtain ⟨h1, h2, h3, h4⟩ := he.rsp_toNat
  refine ⟨hb.2.2.2 i hi, fun h ↦ ?_, fun h ↦ Fr.heapish_not_clean h hcl hi rfl,
    Apart.not_inRange (Apart.symm' hap) hcl.1 hfn hi, hb.1 i hi⟩
  exact Apart.not_inRange (Apart.symm' hb.2.2.1) hcl.1
    (show NoWrap (rspOf c.fr.m0 - BitVec.ofNat 64 (c.fr.S + c.fr.F)) (c.fr.S + c.fr.F + 8) by
      unfold NoWrap
      rw [h3, ← Nat.add_assoc, Nat.sub_add_cancel h1]
      exact h2) hi h

end

end ProverX64V3Clmul.Execute.ExecOnce
