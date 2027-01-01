module

public import ProverX64V3Clmul.Shim.StartK.ExtendLimbs
public import ProverX64V3Clmul.Shim.StartK.FGVwE

/-!
# `start`'s phase G: an entry's values (`vwE` to `ext`)

The entry's `vec_with` granted: the leaf copies its result into the entry's `Vec<F192>` at
`352(%rsp)` (the capacity a word, the pointer and length the 12-byte copy) and calls
`extend_trusted` on the values from the `kv`th, their bytes the input's (`ExtendLimbsSpec`).
- `triples_length`, `triples_get`, `val_word`, `val_byte`: the values' words in the input;
- `valBytes`: the entry's values' bytes; `colAt_vals`: a column holding them;
- `wordOf_bytes`, `frame_keep2`: a word from its bytes, a frame byte a call keeps;
- `EntryCore.frame`: `entry5`'s facts in memory that agrees on the blocks but `more`;
- `vwE_ext`: `extend_trusted`'s call, at `ext`.
-/

namespace ProverX64V3Clmul.Shim.StartK

set_option linter.unusedSectionVars false

open ProverX64V3Clmul.Shim.Start
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End ProverAsm.Model.End.Repr ProverAsm.Model.Shim ProverAsm.Model.Execute
open ProverX64V3Clmul.Shim (RtNow TodoOk)
open ProverAsm.Statement.TranscriptTier (Disjoint stackRegion NotOwned InRegions)
open ProverX64V3Clmul.Shim.DecodeOp (u64At)
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)
open LeanVM.Parameters (E)

@[expose] public section

/-! ## The values' words -/

/-- The words of a list of values, three each. -/
theorem triples_length (L : List E) : (L.flatMap limbWords).length = 3 * L.length := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, limbWords,
      List.length_nil]
    omega

theorem triples_get (L : List E) {i l : Nat} (hi : i < L.length) (hl : l < 3) :
    (L.flatMap limbWords).getD (3 * i + l) 0 = (limbWords L[i]).getD l 0 := by
  induction L generalizing i with
  | nil => simp at hi
  | cons x L ih =>
    cases i with
    | zero =>
      simp only [List.flatMap_cons]
      interval_cases l <;> simp [limbWords]
    | succ i =>
      rw [List.flatMap_cons, show 3 * (i + 1) + l = (3 * i + l) + 3 by omega,
        List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [limbWords])]
      simp only [limbWords, List.length_cons, List.length_nil, Nat.reduceAdd, Nat.add_sub_cancel]
      rw [← List.getD_eq_getElem?_getD, ih (by simpa using hi)]
      simp [limbWords]

section
variable [Host] {c : SC}

/-- `start`'s values are the areas' limbs. -/
theorem ct_values : c.ct.values = c.A.values.map limbWords := rfl

/-- **Limb `l` of value `i`**: its bytes the input's, data memory at the entry; the limb; the
values not wrapping. -/
theorem val_word (h : SHyp c) {i l : Nat} (hi : i < c.A.values.length) (hl : l < 3) :
    (∀ t < 8, c.R (BitVec.ofNat 64 (c.pV + 24 * i + 8 * l) + BitVec.ofNat 64 t) ∧
      (c.m0.dmem.get? (BitVec.ofNat 64 (c.pV + 24 * i + 8 * l) + BitVec.ofNat 64 t)).isSome) ∧
    wordOf c.m0.dmem (BitVec.ofNat 64 (c.pV + 24 * i + 8 * l)) 8 =
      (limbWords c.A.values[i]).getD l 0 ∧
    c.pV + 24 * c.A.values.length ≤ 2 ^ 64 := by
  have hlen := triples_length c.A.values
  have hw : WordArea c.R c.m0.dmem c.pV c.A.values.length (c.A.values.flatMap limbWords) :=
    h.input.2.2.2.2.2.2.2.2.2
  obtain ⟨-, -, hb, hall⟩ := hw.2 (by omega)
  have hk' : 3 * i + l < (c.A.values.flatMap limbWords).length := by rw [hlen]; omega
  have hwk := hall (3 * i + l) hk'
  have hpV : c.pV < 2 ^ 64 := hdr_lt h (i := 14) (by decide)
  have ha : at' (BitVec.ofNat 64 c.pV) (8 * (3 * i + l)) =
      BitVec.ofNat 64 (c.pV + 24 * i + 8 * l) := by
    rw [at', show c.pV + 24 * i + 8 * l = c.pV + 8 * (3 * i + l) by ring, BitVec.ofNat_add]
  rw [ha] at hwk
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpV] at hb
  refine ⟨fun t ht ↦ ?_, ?_, by omega⟩
  · have hbt := hwk.2.1 t (by simp [leBytes]; omega)
    have hR := hwk.2.2 t (by simp [leBytes]; omega)
    exact ⟨hR, by rw [hbt]; rfl⟩
  · rw [natAt_wordOf hwk, ← triples_get c.A.values hi hl, List.getD_eq_getElem _ _ hk']

/-- **Byte `q` of the values**: the input's, data memory at the entry. -/
theorem val_byte (h : SHyp c) {q : Nat} (hq : q < 24 * c.A.values.length) :
    c.R (BitVec.ofNat 64 (c.pV + q)) ∧ (c.m0.dmem.get? (BitVec.ofNat 64 (c.pV + q))).isSome := by
  have hi : q / 24 < c.A.values.length := by omega
  have hl : q % 24 / 8 < 3 := by omega
  obtain ⟨hby, -, -⟩ := val_word h hi hl
  have e : BitVec.ofNat 64 (c.pV + q) =
      BitVec.ofNat 64 (c.pV + 24 * (q / 24) + 8 * (q % 24 / 8)) + BitVec.ofNat 64 (q % 8) := by
    rw [← BitVec.ofNat_add]; congr 1; omega
  rw [e]
  exact hby _ (Nat.mod_lt _ (by decide))

/-- The entry's values' `24 len` bytes from the `kv`th value, as the input holds them. -/
def valBytes (c : SC) (kv len : Nat) : List UInt8 :=
  (List.range (24 * len)).map fun t ↦
    (c.m0.dmem.get? (BitVec.ofNat 64 (c.pV + 24 * kv) + BitVec.ofNat 64 t)).getD 0

theorem valBytes_length (kv len : Nat) : (valBytes c kv len).length = 24 * len := by
  simp [valBytes]

/-- **A value byte's address**, the values' pointer plus `t`. -/
theorem val_addr (kv t : Nat) :
    BitVec.ofNat 64 (c.pV + 24 * kv) + BitVec.ofNat 64 t = BitVec.ofNat 64 (c.pV + (24 * kv + t)) := by
  rw [← BitVec.ofNat_add, Nat.add_assoc]

/-- **The entry's values' bytes** where the input's are: `valBytes`. -/
theorem valBytes_at (h : SHyp c) {kv len : Nat} (hkv : kv + len ≤ c.A.values.length)
    {d : DataMem} (hd : ∀ a, c.R a → (c.m0.dmem.get? a).isSome → d.get? a = c.m0.dmem.get? a) :
    BytesAt d (BitVec.ofNat 64 (c.pV + 24 * kv)) (valBytes c kv len) := fun t ht ↦ by
  rw [valBytes_length] at ht
  obtain ⟨hR, hs⟩ := val_byte h (q := 24 * kv + t) (by omega)
  rw [val_addr, hd _ hR hs]
  simp only [valBytes, List.getElem_map, List.getElem_range]
  rw [val_addr]
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hs
  rw [hb]
  rfl

/-- **A column holding the entry's values**: its header at `v` (capacity and length `len`,
buffer `p`), its buffer's bytes the values'. -/
theorem colAt_vals (h : SHyp c) {d : DataMem} {v : BitVec 64} {p kv len : Nat}
    (hkv : kv + len ≤ c.A.values.length) (hv : Mapped d v 24) (h0 : fieldOf d v 0 = len)
    (h1 : fieldOf d v 1 = p) (h2 : fieldOf d v 2 = len) (hcap : len < 2 ^ 63) (hp0 : p ≠ 0)
    (hpa : p % 8 = 0)
    (hby : ∀ t < 24 * len, d.get? (BitVec.ofNat 64 p + BitVec.ofNat 64 t) =
      c.m0.dmem.get? (BitVec.ofNat 64 (c.pV + 24 * kv) + BitVec.ofNat 64 t)) :
    ProverAsm.Model.End.Repr.ColAt d v ((c.ct.values.drop kv |>.take len).map eOf) := by
  have hxl : ((c.ct.values.drop kv |>.take len).map eOf).length = len := by
    rw [ct_values]; simp only [List.length_map, List.length_take, List.length_drop]; omega
  have hx : ∀ j (hj : j < len), ((c.ct.values.drop kv |>.take len).map eOf)[j]'(by omega) =
      c.A.values[kv + j]'(by omega) := fun j hj ↦ by
    simp only [ct_values, List.getElem_map, List.getElem_take, List.getElem_drop, eOf_limbWords]
  have hmv : ∀ j < len, Moved c.m0.dmem d (BitVec.ofNat 64 (c.pV + 24 * (kv + j)))
      (elemAddr p 24 j) 24 := fun j hj i hi ↦ by
    unfold elemAddr
    rw [addr2, hby _ (by omega), val_addr, val_addr,
      show 24 * kv + (24 * j + i) = 24 * (kv + j) + i by ring]
  have e0 : u64At d v 0 = len := h0
  have e8 : u64At d v (0 + 8) = p := h1
  have e16 : u64At d v (0 + 16) = len := h2
  refine ⟨by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hv,
    by rw [e16, hxl], ?_⟩
  rw [e0, e8]
  refine ⟨by omega, hcap, hp0, hpa, fun j hj ↦ ?_⟩
  have hj' : j < len := by rw [hxl] at hj; exact hj
  have hi : kv + j < c.A.values.length := by omega
  have hl : ∀ l < 3, u64At d (elemAddr p 24 j) (8 * l) = (limbWords c.A.values[kv + j]).getD l 0 :=
    fun l hl ↦ by
      rw [(hmv j hj').u64 (o := 8 * l) (by omega)]
      show wordOf c.m0.dmem (BitVec.ofNat 64 (c.pV + 24 * (kv + j)) + BitVec.ofNat 64 (8 * l)) 8 = _
      rw [← BitVec.ofNat_add]
      exact (val_word h hi hl).2.1
  refine ⟨fun i hi' ↦ ?_, ?_⟩
  · rw [hmv j hj' i hi', ← BitVec.ofNat_add, Nat.add_assoc]
    exact (val_byte h (q := 24 * (kv + j) + i) (by omega)).2
  · rw [hx j hj']
    exact ⟨hl 0 (by decide), hl 1 (by decide), hl 2 (by decide)⟩

/-! ## Frames -/

omit [Host] in
/-- A word from its 8 bytes. -/
theorem wordOf_bytes {d : DataMem} {a x : BitVec 64}
    (hk : ∀ i < 8, d.get? (a + BitVec.ofNat 64 i) = some (byteOf x i)) : wordOf d a 8 = x.toNat :=
  (LibcWitness.wordAt_of_byteOf (d := d) (a := a) (x := x) fun i hi ↦ by
    simp only [List.length_map, List.length_range] at hi
    rw [hk i hi]
    simp).2

omit [Host] in
theorem fieldOf_zero (d : DataMem) (a : BitVec 64) : fieldOf d a 0 = wordOf d a 8 := by
  unfold fieldOf
  rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- **A frame byte a call keeps**: off the call's ranges `clim` and the leaf's writes `lim`. -/
theorem frame_keep2 (h : SHyp c) {A : Cut2} (hrs : A.rs.take 6 = baseRs) {g : Nat → BitVec 64}
    (hfx : Fixed c.m0 fsz g) {d : MachineData} {ret : BitVec 64} {lim clim : List (Nat × Nat × Nat)}
    (h0 : ∀ q ∈ lim, q.1 = 0) (h0' : ∀ q ∈ clim, q.1 = 0) {d1 d2 : DataMem}
    (hfr : ∀ a, InFrame c a → ¬ InLim (A.env g d ret) clim a → ¬ InLim (A.env g d ret) lim a →
      d2.get? a = d1.get? a)
    {o : Nat} (ho : o < fsz + 8) (hout : ∀ q ∈ lim, o < q.2.1 ∨ q.2.2 ≤ o)
    (hout' : ∀ q ∈ clim, o < q.2.1 ∨ q.2.2 ≤ o) :
    d2.get? (c.base + BitVec.ofNat 64 o) = d1.get? (c.base + BitVec.ofNat 64 o) :=
  hfr _ (inFrame_of h (o := o) (n := 1) (by decide) (by omega) (by
      show (c.base + BitVec.ofNat 64 o - (c.base + BitVec.ofNat 64 o)).toNat < 1
      simp))
    (frame_not_lim h hrs hfx h0' ho hout') (frame_not_lim h hrs hfx h0 ho hout)

/-- **`entry5`'s facts in other memory**: memory that agrees on the blocks `start` owns but `more`
and on the hint map's header, `SBase` there, over ghosts that agree on the ones they read. -/
theorem EntryCore.frame {g G : Nat → BitVec 64} {d d2 : MachineData} {names : List String}
    {prog : List Op} {byPc : List (Nat × List RHint)} {w : List (String × List (List E))}
    {k ke j : Nat} {es : List (List E)} {more : List HeapBlock}
    (hE : EntryCore c g d names prog byPc w k ke j es more) (h97 : (g 97).toNat = j)
    (hg : ∀ i, (30 ≤ i ∧ i < 36) ∨ (52 ≤ i ∧ i < 55) ∨ i = 84 ∨ i = 85 ∨ i = 87 ∨ i = 92 ∨
      i = 39 ∨ i = 38 ∨ i = 89 ∨ i = 90 ∨ i = 91 ∨ i = 95 ∨ i = 96 ∨ i = 97 → G i = g i)
    (hblk : ∀ b ∈ nameOpBlocks g ++ hintsBlocks d.dmem c.mapA ++
      wBlocks d.dmem (g 53).toNat (g 54).toNat (g 52).toNat ++
      (vecBlock 1 (g 89).toNat (g 90).toNat ++ innerBlocks d.dmem (g 96) 0 (g 97).toNat ++
        vecBlock 24 (g 95).toNat (g 96).toNat), AgreeAt d.dmem d2.dmem b.1 b.2)
    (hhdr : AgreeAt d.dmem d2.dmem c.mapA 48)
    (hb : SBase c (nameOpBlocks g ++ hintsBlocks d.dmem c.mapA ++
      wBlocks d.dmem (g 53).toNat (g 54).toNat (g 52).toNat ++
      (vecBlock 1 (g 89).toNat (g 90).toNat ++ innerBlocks d.dmem (g 96) 0 (g 97).toNat ++
        vecBlock 24 (g 95).toNat (g 96).toNat ++ more)) d2) :
    EntryCore c G d2 names prog byPc w k ke j es more := by
  obtain ⟨⟨hk, h84, h85⟩, hidx, hle, hes, h87, h92, h39, h38, hNS, h95, h96, h96a, hcap, hbody,
    hG⟩ := hE
  have hagM : ∀ b ∈ vecBlock 1 (g 89).toNat (g 90).toNat ++
      innerBlocks d.dmem (g 96) 0 (g 97).toNat ++ vecBlock 24 (g 95).toNat (g 96).toNat,
      AgreeAt d.dmem d2.dmem b.1 b.2 := fun b hb ↦ hblk b (List.mem_append_right _ hb)
  have hG2 := (GCore.frame hG (fun b hb i hi ↦ hblk b (List.mem_append_left _ hb) i hi) hhdr
    hb).1
  have hG3 := GCore.congr (g' := G) (fun i h1 h2 ↦ hg i (.inl ⟨h1, h2⟩))
    (fun i h1 h2 ↦ hg i (.inr (.inl ⟨h1, h2⟩))) hG2
  rw [h97, ← hes] at hagM hG3
  obtain ⟨hbody2, hI2⟩ := streamVec_frame (d' := d2.dmem) (p := g 96) hbody fun b hb i hi ↦ by
    refine hagM b ?_ i hi
    rcases List.mem_append.mp hb with hb | hb
    · exact List.mem_append_left _ (List.mem_append_right _ hb)
    · exact List.mem_append_right _ hb
  have hNS2 : NameStr d2.dmem (g 89).toNat (g 90).toNat (g 91).toNat names[(c.A.streams[k]!).1]! :=
    hNS.frame fun t ht ↦ by
      have hcap0 : (g 89).toNat ≠ 0 := by have := hNS.1; omega
      exact hagM (BitVec.ofNat 64 (g 90).toNat, 1 * (g 89).toNat)
        (List.mem_append_left _ (List.mem_append_left _ (by unfold vecBlock; simp [hcap0])))
        t (by have := hNS.1; omega)
  have e : ∀ i, (30 ≤ i ∧ i < 36) ∨ (52 ≤ i ∧ i < 55) ∨ i = 84 ∨ i = 85 ∨ i = 87 ∨ i = 92 ∨
      i = 39 ∨ i = 38 ∨ i = 89 ∨ i = 90 ∨ i = 91 ∨ i = 95 ∨ i = 96 ∨ i = 97 → G i = g i := hg
  refine ⟨⟨hk, ?_, ?_⟩, hidx, hle, hes, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hcap, ?_, ?_⟩
  · rw [e 84 (by decide)]; exact h84
  · rw [e 85 (by decide)]; exact h85
  · rw [e 87 (by decide)]; exact h87
  · rw [e 92 (by decide)]; exact h92
  · rw [e 39 (by decide)]; exact h39
  · rw [e 38 (by decide)]; exact h38
  · rw [e 89 (by decide), e 90 (by decide), e 91 (by decide)]; exact hNS2
  · rw [e 95 (by decide)]; exact h95
  · rw [e 96 (by decide)]; exact h96
  · rw [e 96 (by decide)]; exact h96a
  · rw [e 95 (by decide), e 96 (by decide)]; exact hbody2
  · rw [e 89 (by decide), e 90 (by decide), e 95 (by decide), e 96 (by decide), e 97 (by decide),
      h97, ← hes, hI2]
    exact hG3

/-! ## `extend_trusted`'s call -/

/-- `extend_trusted`'s results' words: the entry's `Vec<F192>` at `352(%rsp)` (ghosts `69`, `70`,
`99`). -/
def extM : List (Nat × Nat × Nat) := [(0, 360, 69), (0, 368, 70), (0, 376, 99)]

/-- **An entry's `vec_with` granted**: `extend_trusted` copies its values into its `Vec<F192>`, at
`ext`. -/
theorem vwE_ext (h : SHyp c) (hext : ExtendLimbsSpec c.rt c.S)
    {g : Nat → BitVec 64} {s : MachineState} (hA : AtS c vwE (PVwE c) g s) {s1 : MachineState}
    (hm : Match (vwE.envAt c.k g s.data) wVwE.S1 s1.data)
    (hc : (SBool.cmp .eq .W64 (.var 69) (.lit 18446744073709551615)).eval
      (vwE.envAt c.k g s.data) = false)
    (hpc : Stop.Ok (vwE.envAt c.k g s.data) c.k s1
      (.call ProverX64V3Clmul.Prove.DecodeClosure7Map.entryLabel 509)) :
    Eventually (step1 Host.exe)
      (fun s2 ↦ AtS c ext (PExt c) (gC σVwE1_ext [] extM (vwE.envAt c.k g s.data) s2.data) s2)
      s1 := by
  obtain ⟨o, names, prog, byPc, w, k, ke, kv, j, len, lens, es, hLE, hlens, h98, hkvl, h41, h40,
    h97, hbr⟩ := hA.p
  have henv : (vwE.envAt c.k g s.data).vars = g := rfl
  have h69 : g 69 ≠ BitVec.ofNat 64 18446744073709551615 := cond_neF hc
  obtain ⟨⟨n69, h71, h70, h70a, hcap⟩, hE⟩ : NewVecAt g 24 len ∧
      EntryCore c g s.data names prog byPc w k ke j es (vecBlock 24 (g 69).toNat (g 70).toNat) := by
    rcases hbr with ⟨⟨he, -⟩, -⟩ | hr
    · exact absurd he h69
    · exact hr
  have hE0 := hE
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hG⟩ := hE0
  have := h.rsp
  have hbt := SC.base_toNat h
  have hfsz : fsz = 976 := rfl
  have hrs : vwE.rs.take 6 = baseRs := rfl
  obtain ⟨hok, hlim, hcv, hrsp0, hrdi0, hrsi0, hrdx0⟩ := ckVwE1_ext
  have hw := callOk2_ww hok
  have hclim : limOk vwE [(0, 360, 384)] = true := by decide +kernel
  have hfr0 : (vwE.envAt c.k g s.data).regions[0]? = some (c.base, fsz + 8) :=
    base0 rfl hA.fixed s.data _
  have hb0 : (vwE.envAt c.k g s.data).base 0 = c.base := Env.base_eq hfr0
  have hrdi : reg s1.data .rdi = c.base + BitVec.ofNat 64 360 := leaf_ptr0 rfl hA.fixed hm hrdi0
  have hrsi : reg s1.data .rsi = g 40 := hm.regs .rsi _ hrsi0
  have hk1 : KeptRel (rtRel c.σ₀.own) c.m0.dmem s1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  ------------------------------------------------------------------ the entry's `Vec` at `352(%rsp)`
  obtain ⟨hlo, hhi⟩ := copy12_of_match hm hfr0 (by decide) cpVwE1
  have hcw : ∀ i < 8, s1.data.dmem.get? (c.base + BitVec.ofNat 64 360 + BitVec.ofNat 64 i) =
      some (byteOf (g 69) i) := fun i hi ↦ by
    rw [ProverAsm.Model.End.Repr.addr_add, hm.mem 0 c.base (fsz + 8) hfr0 (360 + i) (by omega)]
    unfold memByte
    rw [cpVwE1c i hi]
    rfl
  have f0 : fieldOf s1.data.dmem (c.base + BitVec.ofNat 64 360) 0 = len := by
    rw [fieldOf_zero, wordOf_bytes hcw, n69]
  have f1 : fieldOf s1.data.dmem (c.base + BitVec.ofNat 64 360) 1 = (g 70).toNat := by
    rw [fieldOf_frame, fieldOf_zero]
    exact wordOf_bytes fun i hi ↦ by rw [ProverAsm.Model.End.Repr.addr_add]; exact hlo i hi
  have f2 : fieldOf s1.data.dmem (c.base + BitVec.ofNat 64 360) 2 = 0 := by
    rw [fieldOf_frame, fieldOf_zero,
      wordOf_bytes (x := g 71) fun i hi ↦ by rw [ProverAsm.Model.End.Repr.addr_add]; exact hhi i hi,
      h71]
    rfl
  ------------------------------------------------------------------ the values
  set vs := valBytes c kv len with hvsd
  have hvl : vs.length = 24 * len := valBytes_length kv len
  have hval_end : len ≠ 0 → c.pV + 24 * c.A.values.length ≤ 2 ^ 64 := fun hl ↦
    (val_word h (i := 0) (l := 0) (by omega) (by decide)).2.2
  have h40v : len ≠ 0 → g 40 = BitVec.ofNat 64 (c.pV + 24 * kv) := fun hl ↦ by
    have hne : c.A.values.length ≠ 0 := by omega
    apply BitVec.eq_of_toNat_eq
    rw [h40, BitVec.toNat_ofNat]
    unfold areaPtr
    rw [ite_eq_right hne]
  have hRS : ∀ t < 24 * len, c.R (BitVec.ofNat 64 (c.pV + 24 * kv) + BitVec.ofNat 64 t) ∧
      (c.m0.dmem.get? (BitVec.ofNat 64 (c.pV + 24 * kv) + BitVec.ofNat 64 t)).isSome :=
    fun t ht ↦ by rw [val_addr]; exact val_byte h (by omega)
  have hHS : ∀ t < 24 * len, c.Held (BitVec.ofNat 64 (c.pV + 24 * kv) + BitVec.ofNat 64 t) :=
    fun t ht ↦ held_R h (hRS t ht).1 (hRS t ht).2
  have hnwSr : len ≠ 0 → NoWrap (BitVec.ofNat 64 (c.pV + 24 * kv)) (24 * len) := fun hl ↦ by
    have := hval_end hl
    unfold NoWrap
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have h98' : g 98 = BitVec.ofNat 64 len := by
    apply BitVec.eq_of_toNat_eq; rw [h98, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hx40 : (Sym.bin .add .W64 (.var 40) (.bin .mul .W64 (.bin .add .W64 (.var 98)
      (.bin .mul .W64 (.var 98) (.lit 2))) (.lit 8))).eval (vwE.envAt c.k g s.data) =
      g 40 + BitVec.ofNat 64 (24 * len) := by
    show BinOp.apply .add .W64 (g 40) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g 98)
      (BinOp.apply .mul .W64 (g 98) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    congr 1
    rw [h98']
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show len < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 2 < 2 ^ 64 by decide),
      Nat.mod_eq_of_lt (show len * 2 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show len + len * 2 < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 8 < 2 ^ 64 by decide), show (len + len * 2) * 8 = 24 * len by ring]
  have hrdx : reg s1.data .rdx = reg s1.data .rsi + BitVec.ofNat 64 vs.length := by
    rw [show reg s1.data .rdx = _ from hm.regs .rdx _ hrdx0, hx40, hrsi, hvl]
  ------------------------------------------------------------------ the blocks
  set X := nameOpBlocks g ++ hintsBlocks s.data.dmem c.mapA ++
    wBlocks s.data.dmem (g 53).toNat (g 54).toNat (g 52).toNat with hXd
  set M := vecBlock 1 (g 89).toNat (g 90).toNat ++ innerBlocks s.data.dmem (g 96) 0 (g 97).toNat ++
    vecBlock 24 (g 95).toNat (g 96).toNat with hMd
  set Bn : HeapBlock := (BitVec.ofNat 64 (g 70).toNat, 24 * len) with hBnd
  have hBnL : len ≠ 0 → Bn ∈ vecBlock 24 (g 69).toNat (g 70).toNat := fun hl ↦ by
    rw [n69]; unfold vecBlock; simp [hl, hBnd]
  have hBnT : len ≠ 0 → Bn ∈ X ++ (M ++ vecBlock 24 (g 69).toNat (g 70).toNat) := fun hl ↦
    List.mem_append_right _ (List.mem_append_right _ (hBnL hl))
  obtain ⟨-, ⟨σ0, hn0, ht0, -⟩, -, -, -⟩ := hG.base
  have hnd : (X ++ M ++ vecBlock 24 (g 69).toNat (g 70).toNat).Nodup := by
    rw [List.append_assoc]; exact ht0.1
  have hne_XM : len ≠ 0 → ∀ b ∈ X ++ M, b ≠ Bn := fun hl b hb he ↦
    List.disjoint_of_nodup_append hnd hb (he ▸ hBnL hl)
  have e0 : BitVec.ofNat 64 (g 70).toNat + BitVec.ofNat 64 (24 * 0) = BitVec.ofNat 64 (g 70).toNat := by
    rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  let T : BitVec 64 → Prop := fun a ↦
    InRange (BitVec.ofNat 64 (g 70).toNat + BitVec.ofNat 64 (24 * 0)) vs.length a
  have hTl : ∀ a, T a → len ≠ 0 := fun a ha hl ↦ by
    have ha' : _ < vs.length := ha
    rw [hvl, hl] at ha'
    omega
  have hBnm : len ≠ 0 → Bn ∈ σ0.live ∧ NoWrap Bn.1 Bn.2 := fun hl ↦
    ⟨(ht0.2 Bn (hBnT hl)).1, (hn0.2.1.2.2 Bn (ht0.2 Bn (hBnT hl)).1).2.1⟩
  have hTB : ∀ a, T a → ∃ t < 24 * len, a = Bn.1 + BitVec.ofNat 64 t := fun a ha ↦ by
    have hl := hTl a ha
    have ha2 : InRange (BitVec.ofNat 64 (g 70).toNat + BitVec.ofNat 64 (24 * 0)) vs.length a := ha
    rw [e0, hvl] at ha2
    have ha' : InRange Bn.1 (24 * len) a := ha2
    obtain ⟨t, ht, he⟩ := ProverX64V3Clmul.Shim.inRange_exists (hBnm hl).2 ha'
    exact ⟨t, ht, he⟩
  have hT : ∀ a, T a → c.rc.Fresh a := fun a ha ↦ by
    obtain ⟨t, ht, rfl⟩ := hTB a ha
    exact (ht0.2 Bn (hBnT (hTl _ ha))).2.1 t ht
  have hnotT : ∀ b ∈ X ++ M, ∀ i < b.2, ¬ T (b.1 + BitVec.ofNat 64 i) := fun b hb i hi hT' ↦ by
    have hl := hTl _ hT'
    obtain ⟨t, ht, he⟩ := hTB _ hT'
    have hbm : b ∈ X ++ (M ++ vecBlock 24 (g 69).toNat (g 70).toNat) := by
      rw [← List.append_assoc]; exact List.mem_append_left _ hb
    exact live_apart hn0.2.1 (ht0.2 b hbm).1 (hBnm hl).1 (hne_XM hl b hb) hi ht he
  refine plain_call h hrs rfl hA hG.base (fun r _ _ h6 hr ↦ absurd (regions_lt hr)
      (by show ¬ r < 6; omega)) hm hpc hw hlim hrsp0 (fun σ ↦ hext σ vs) rfl (res := [])
    (resM := extM) hok (by decide) rfl rfl hcv hclim (by decide) (T := T) hT (fun _ ↦ [])
    (fun σ hn ht hpre hdf hkp hrsp hsame hag ↦ ?_) fun σ d2 hb1 hn1 hsame hb2 hfr hblk _ hq ↦ ?_
  · ------------------------------------------------------------------ the precondition, the post
    have hRsame : ∀ a, c.R a → (c.m0.dmem.get? a).isSome →
        s1.data.dmem.get? a = c.m0.dmem.get? a := fun a hR hs ↦
      (hsame a (R_not_lim h hrs hA.fixed hlim (by decide) hR)).trans (hG.base.2.2.1 a hR hs)
    obtain ⟨hmV, hnwV, hapV, hnoV, hgV⟩ :=
      obj_frame h hn hkp hrsp (o := 360) (n := 24) (by decide) (by decide) (by decide)
    have hnwS : NoWrap (rspOf s1.data - BitVec.ofNat 64 c.S) (c.S + 8) := by
      unfold NoWrap
      rw [hrsp, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    refine ⟨⟨⟨hdf, hpre, fun q hq ↦ ?_, ?_⟩, ?_, hrdx, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp only [Callees.objAddrs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      subst hq
      rw [hrdi]
      exact ⟨hmV, hnwV, hapV, hnoV, hgV⟩
    · simp only [Callees.objAddrs, List.map_cons, List.map_nil]
      exact List.pairwise_singleton _ _
    · -- The values' bytes.
      rw [hrsi]
      by_cases hl : len = 0
      · exact fun t ht ↦ absurd ht (by rw [hvl, hl]; omega)
      · rw [h40v hl]
        exact valBytes_at h hkvl hRsame
    · rw [hvl]; exact Nat.mul_mod_right 24 len
    · rw [hrdi, f2, f0, hvl]; omega
    · rw [hrdi, f0]; omega
    · rw [hrdi, f0, f1]
      intro hl
      exact (ht.2 Bn (hBnT hl)).1
    · -- The four regions apart.
      rw [hrdi, hrsi, f0, f1, hvl]
      intro hne
      have hl : len ≠ 0 := by omega
      rw [h40v hl]
      have hBl : Bn ∈ σ.live := (ht.2 Bn (hBnT hl)).1
      have hBnw : NoWrap Bn.1 Bn.2 := (hn.2.1.2.2 Bn hBl).2.1
      have hfresh : ∀ i < 24 * len, c.rc.Fresh (Bn.1 + BitVec.ofNat 64 i) := (ht.2 Bn (hBnT hl)).2.1
      have hfrB : Apart (c.base + BitVec.ofNat 64 360) 24 Bn.1 Bn.2 :=
        apart_of_bytes (by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega)
          hBnw (by decide) (by show 0 < 24 * len; omega) fun i hi hin ↦
            (held_inFrame h (inFrame_of h (o := 360) (n := 24) (by decide) (by omega) hin)).not_fresh
              (hfresh i hi)
      have hBS : Apart Bn.1 Bn.2 (rspOf s1.data - BitVec.ofNat 64 c.S) (c.S + 8) :=
        apart_symm (apart_of_bytes hnwS hBnw (by omega) (by show 0 < 24 * len; omega)
          fun i hi hin ↦ scratchRet_not_fresh h hrsp hin (hfresh i hi))
      have hSrB : Apart (BitVec.ofNat 64 (c.pV + 24 * kv)) (24 * len) Bn.1 Bn.2 :=
        apart_of_bytes (hnwSr hl) hBnw (by omega) (by show 0 < 24 * len; omega) fun i hi hin ↦ by
          obtain ⟨t, ht', he⟩ := ProverX64V3Clmul.Shim.inRange_exists (hnwSr hl) hin
          have := (hHS t ht').not_fresh
          rw [← he] at this
          exact this (hfresh i hi)
      have hSrV : Apart (BitVec.ofNat 64 (c.pV + 24 * kv)) (24 * len) (c.base + BitVec.ofNat 64 360) 24 :=
        apart_of_bytes (hnwSr hl) hnwV (by omega) (by decide) fun i hi hin ↦ by
          obtain ⟨t, ht', he⟩ := ProverX64V3Clmul.Shim.inRange_exists (hnwSr hl) hin
          have hR := (hRS t ht').1
          rw [← he] at hR
          exact (h.areas _ hR).2.1 (frame_scratch h (inFrame_of h (o := 360) (n := 24) (by decide)
            (by omega) (ProverX64V3Clmul.Shim.inRange_of hnwV hi)))
      have hSrS : Apart (BitVec.ofNat 64 (c.pV + 24 * kv)) (24 * len)
          (rspOf s1.data - BitVec.ofNat 64 c.S) (c.S + 8) :=
        apart_of_bytes (hnwSr hl) hnwS (by omega) (by omega) fun i hi hin ↦ by
          obtain ⟨t, ht', he⟩ := ProverX64V3Clmul.Shim.inRange_exists (hnwSr hl) hin
          have hR := (hRS t ht').1
          rw [← he] at hR
          exact (h.areas _ hR).2.1 (scratchRet_stack h hrsp (ProverX64V3Clmul.Shim.inRange_of hnwS hi))
      refine ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr
        ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩⟩⟩⟩
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        exacts [hnwSr hl, hBnw, hnwV, hnwS]
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
        rcases hr with rfl | rfl | rfl
        exacts [hSrB, hSrV, hSrS]
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
        rcases hr with rfl | rfl
        exacts [apart_symm hfrB, hBS]
      · simp only [List.mem_singleton] at hr
        subst hr
        exact hapV
    · -- The values none of the runtime's.
      rintro q ⟨r, hr, hq⟩
      simp only [List.mem_singleton] at hr
      subst hr
      dsimp only at hq
      rw [hrsi, hvl] at hq
      by_cases hl : len = 0
      · exact absurd hq (by unfold InRange; rw [hl]; omega)
      rw [h40v hl] at hq
      obtain ⟨t, ht', rfl⟩ := ProverX64V3Clmul.Shim.inRange_exists (hnwSr hl) hq
      exact fun hown ↦ (hHS t ht').not_fresh (hn.2.2.2 _ hown)
    · -- The post: `extend_trusted` writes the `Vec` and the buffer past its length.
      rintro m' ⟨hdf', σ', hrp, hng, hlive, -, -, -, -, hH⟩
      refine ⟨hdf', hH, σ', _, hrp, fun a ha ↦ ?_, hng, by rw [hlive]; rfl, List.nodup_nil,
        fun _ hb ↦ (List.not_mem_nil hb).elim⟩
      rcases ha with ha | ha
      · refine .inl ⟨(0, 360, 384), by simp, c.base, fsz + 8, hfr0, ?_⟩
        have hx : (c.base + BitVec.ofNat 64 360).toNat = c.base.toNat + 360 :=
          toNat_add_ofNat _ _ (by omega)
        rw [hrdi, inRange_iff (by omega), hx] at ha
        exact ⟨by simp only; omega, by simp only; omega⟩
      · refine .inr ?_
        rw [hrdi, f1, f2] at ha
        exact ha
  · ------------------------------------------------------------------ `ext`'s facts
    obtain ⟨hdf', σ', hrp, hng, hlive, hf0, hf1, hf2, hby, hH⟩ := hq
    rw [hrdi] at hf0 hf1 hf2 hby
    rw [f0] at hf0
    rw [f1] at hf1
    rw [f2, hvl] at hf2
    rw [f1, f2, e0] at hby
    have hkd : KeptRel (rtRel c.σ₀.own) c.m0.dmem d2.dmem := hk1.trans_rt hrp.keep (fun _ h ↦ h) hn1.2.2.2
    -- The frame but the entry's `Vec` and the leaf's writes kept.
    have hvLim : ∀ q ∈ ([(0, 0, 8), (0, 176, 184), (0, 368, 372), (0, 360, 368), (0, 372, 380),
        (0, 380, 384)] : List (Nat × Nat × Nat)), q.1 = 0 := by decide
    have hhdr : AgreeAt s.data.dmem d2.dmem c.mapA 48 := fun i hi ↦ by
      show d2.dmem.get? (c.base + BitVec.ofNat 64 (slot 608) + BitVec.ofNat 64 i) =
        s.data.dmem.get? (c.base + BitVec.ofNat 64 (slot 608) + BitVec.ofNat 64 i)
      rw [ProverAsm.Model.End.Repr.addr_add]
      exact frame_keep2 h hrs hA.fixed hvLim (by decide) hfr (by simp only [slot]; omega)
        (fun q hq ↦ by
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [slot] <;> omega)
        (fun q hq ↦ by
          simp only [List.mem_singleton] at hq
          subst hq; simp only [slot]; omega)
    -- The ghosts after the call.
    have hwd : ∀ o, 8 ≤ o → o + 8 ≤ fsz + 8 →
        (word d2.dmem (c.base + BitVec.ofNat 64 o)).toNat =
          fieldOf d2.dmem (c.base + BitVec.ofNat 64 o) 0 := fun o h8 ho ↦ by
      rw [fieldOf_zero]
      exact word_toNat' fun i hi ↦ by
        rw [ProverAsm.Model.End.Repr.addr_add]; exact held_kept hkd (held_frame h (by omega))
    have hkeep : ∀ i, i ≠ 40 → i ≠ 69 → i ≠ 70 → i ≠ 99 →
        gC σVwE1_ext [] extM (vwE.envAt c.k g s.data) d2 i = g i := fun i a0 a1 a2 a3 ↦ by
      rw [gC_sv rfl (by simp [extM, a1.symm, a2.symm, a3.symm])]
      unfold sv σVwE1_ext
      by_cases e87 : i = 87
      · subst e87; rfl
      by_cases e92 : i = 92
      · subst e92; rfl
      rw [lookup_none (by simp; omega)]
      rfl
    have g40 : gC σVwE1_ext [] extM (vwE.envAt c.k g s.data) d2 40 = g 40 + BitVec.ofNat 64 (24 * len) := by
      rw [gC_sv rfl (by simp [extM])]
      exact hx40
    have g69 : (gC σVwE1_ext [] extM (vwE.envAt c.k g s.data) d2 69).toNat = len := by
      rw [gC_mem (q := (0, 360, 69)) rfl rfl, hb0, hwd 360 (by omega) (by omega), hf0]
    have g70 : gC σVwE1_ext [] extM (vwE.envAt c.k g s.data) d2 70 = g 70 := by
      apply BitVec.eq_of_toNat_eq
      rw [gC_mem (q := (0, 368, 70)) rfl rfl, hb0, hwd 368 (by omega) (by omega),
        show (368 : Nat) = 360 + 8 * 1 from rfl, ← fieldOf_frame d2.dmem 360 1, hf1]
    have g99 : (gC σVwE1_ext [] extM (vwE.envAt c.k g s.data) d2 99).toNat = len := by
      rw [gC_mem (q := (0, 376, 99)) rfl rfl, hb0, hwd 376 (by omega) (by omega),
        show (376 : Nat) = 360 + 8 * 2 from rfl, ← fieldOf_frame d2.dmem 360 2, hf2]
      omega
    -- `entry5`'s facts, the new block still the entry's.
    have hblk' : ∀ b ∈ X ++ M, AgreeAt s.data.dmem d2.dmem b.1 b.2 := fun b hb i hi ↦ by
      have hbm : b ∈ X ++ (M ++ vecBlock 24 (g 69).toNat (g 70).toNat) := by
        rw [← List.append_assoc]; exact List.mem_append_left _ hb
      exact hblk b hbm i hi (hnotT b hb i hi)
    have hEC := EntryCore.frame (G := gC σVwE1_ext [] extM (vwE.envAt c.k g s.data) d2) hE h97
      (fun i hi ↦ hkeep i (by omega) (by omega) (by omega) (by omega)) hblk' hhdr
      (by simpa only [List.append_nil] using hb2)
    have hvb : vecBlock 24 (gC σVwE1_ext [] extM (vwE.envAt c.k g s.data) d2 69).toNat
        (gC σVwE1_ext [] extM (vwE.envAt c.k g s.data) d2 70).toNat =
        vecBlock 24 (g 69).toNat (g 70).toNat := by rw [g69, g70, n69]
    -- The column.
    have hcol : ProverAsm.Model.End.Repr.ColAt d2.dmem (c.base + BitVec.ofNat 64 360)
        ((c.ct.values.drop kv |>.take len).map eOf) := by
      refine colAt_vals h hkvl (fun i hi ↦ ?_) hf0 hf1 (by rw [hf2]; omega) (by omega)
        (fun h0 ↦ h70 (BitVec.eq_of_toNat_eq (by simpa using h0))) h70a fun t ht ↦ ?_
      · rw [ProverAsm.Model.End.Repr.addr_add]; exact held_kept hkd (held_frame h (by omega))
      · have hb' := hby t (by rw [hvl]; exact ht)
        rw [hb']
        simp only [hvsd, valBytes, List.getElem_map, List.getElem_range]
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hRS t ht).2
        rw [hb]
        rfl
    have hroom : len ≤ (c.ct.values.drop kv).length := by
      rw [List.length_drop, ct_values, List.length_map]; omega
    have hdd : (c.ct.values.drop kv).drop len = c.ct.values.drop (kv + len) := by
      rw [List.drop_drop]
    have hlead := hLE.2.trans fun r ↦ Leads.bind_left (entriesAt_reserve hroom) r
    rw [hdd] at hlead
    refine ⟨o ++ [true], names, prog, byPc, w, k, ke, kv, j, len, lens, es, ⟨hLE.1, hlead⟩, hlens,
      hkvl, ?_, ?_, ?_, g69, g99, ?_, hcol, ?_⟩
    · rw [hkeep 41 (by decide) (by decide) (by decide) (by decide)]; exact h41
    · rw [g40, add_mod64 h40 rfl, BitVec.toNat_ofNat]
      congr 1; ring
    · rw [hkeep 97 (by decide) (by decide) (by decide) (by decide)]; exact h97
    · rw [g70]; exact h70
    · rw [hvb]; exact hEC

end

end

end ProverX64V3Clmul.Shim.StartK
