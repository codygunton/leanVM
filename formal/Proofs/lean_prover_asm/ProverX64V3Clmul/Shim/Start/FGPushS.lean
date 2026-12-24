module

public import ProverX64V3Clmul.Shim.Start.FGPushE

/-!
# `start`'s phase G: a stream pushed into the witness (`pushE` or `sVec` to `pushW5`)

A stream done (`SDone`): the leaf copies the element `(String, Vec<Vec<F192>>)` (the name's words
`208`, `64`, `184(%rsp)`, the stream's `264(%rsp)`) to `16(%rsp)` and calls
`push_mut::<(String, Vec<Vec<F192>>)>` on the witness at `240(%rsp)`, which copies its 48 bytes to
the buffer's slot `k` (`PushMutSpecH`, size 48). Two leaves reach that call: `pushE`'s, the last
entry pushed, and `sVec`'s, a stream with no value count.
- `elemBytes`, `elemPiece_byte`: the element's bytes, as the leaves' writes hold them;
- `restrict_of_mem'`, `witnessElem_of`: a witness element from its parts;
- `witVec_prefix`: the witness's elements in memory that agrees on them and their slots;
- `done_pushW5`: `push_mut`'s call from a stream done, at `pushW5`;
- `pushE_done`, `sVec_done`: the two leaves' streams done.
-/

namespace ProverX64V3Clmul.Shim.Start

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End ProverAsm.Model.End.Repr ProverAsm.Model.Shim ProverAsm.Model.Execute
open ProverX64V3Clmul.Shim (RtNow TodoOk)
open ProverAsm.Statement.TranscriptTier (Disjoint stackRegion NotOwned InRegions)
open ProverX64V3Clmul.Shim.DecodeOp (u64At)
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)
open LeanVM.Parameters (E)

@[expose] public section

/-! ## The element's bytes -/

/-- The element's 48 bytes, as ghosts `89` to `91` (the name) and `95` to `97` (the stream) hold
them. -/
def elemBytes (g : Nat → BitVec 64) : List UInt8 :=
  (List.range 48).map fun t ↦ byteOf (g ([89, 90, 91, 95, 96, 97].getD (t / 8) 0)) (t % 8)

theorem elemBytes_length (g : Nat → BitVec 64) : (elemBytes g).length = 48 := by
  simp [elemBytes]

theorem elemBytes_get (g : Nat → BitVec 64) {t : Nat} (ht : t < (elemBytes g).length) :
    (elemBytes g)[t] = byteOf (g ([89, 90, 91, 95, 96, 97].getD (t / 8) 0)) (t % 8) := by
  simp [elemBytes]

/-- **A copied element's byte** (`elemPiece`): byte `t` of the element's words. -/
theorem elemPiece_byte [Kraken.Labels] (env : Env) {t : Nat} (ht : t < 48) :
    byteOf ((elemPiece t).1.eval env) (elemPiece t).2 =
      byteOf (env.vars ([89, 90, 91, 95, 96, 97].getD (t / 8) 0)) (t % 8) := by
  unfold elemPiece
  by_cases h4 : t / 8 = 4
  · simp only [h4, ↓reduceIte]
    by_cases hl : t % 8 < 4
    · simp only [hl, ↓reduceIte, eval_bytes]
      rw [byteOf_bytesOf' _ hl (by omega), Nat.zero_add]
      rfl
    · simp only [hl, ↓reduceIte, eval_bytes]
      rw [byteOf_bytesOf' _ (show t % 8 - 4 < 4 by omega) (by omega),
        show 4 + (t % 8 - 4) = t % 8 by omega]
      rfl
  · simp only [h4, ↓reduceIte]
    rfl

/-! ## A witness element -/

/-- `restrict_of_mem` for any offset in the block. -/
theorem restrict_of_mem' {d : DataMem} {bl : List HeapBlock} {b : HeapBlock} (hb : b ∈ bl) {i : Nat}
    (hi : i < b.2) :
    (restrict d bl).get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i) := by
  have e : BitVec.ofNat 64 i = BitVec.ofNat 64 (i % 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [e]
  exact restrict_of_mem hb (by have := Nat.mod_le i (2 ^ 64); omega) (Nat.mod_lt _ (by decide))

/-- **A witness element from its parts**: its 48 bytes data memory, the name's `String` at `0`,
the stream's columns at `24`. -/
theorem witnessElem_of {d : DataMem} {e : BitVec 64} {name : String} {es : List (List E)}
    (hm : Mapped d e 48) (hN : NameStr d (fieldOf d e 0) (fieldOf d e 1) (fieldOf d e 2) name)
    (h5 : fieldOf d e 5 = es.length)
    (hb : VecBody d 24 8 (ProverAsm.Model.End.Repr.ColAt d) (fieldOf d e 3) (fieldOf d e 4) es) :
    shimRepr.witnessElem d e (name, es) := by
  show ElemAt (restrict d ((e, 48) :: elemBlocks d e)) e (name, es)
  have hag : ∀ b ∈ (e, 48) :: elemBlocks d e,
      AgreeAt d (restrict d ((e, 48) :: elemBlocks d e)) b.1 b.2 := fun b hb i hi ↦
    restrict_of_mem' hb hi
  have h48 := hag (e, 48) List.mem_cons_self
  have hm' := h48.mapped hm
  have hf : ∀ o, o + 8 ≤ 48 →
      u64At (restrict d ((e, 48) :: elemBlocks d e)) e o = u64At d e o := fun o ho ↦ h48.u64 ho
  have hmem : ∀ b ∈ elemBlocks d e, b ∈ (e, 48) :: elemBlocks d e := fun b hb ↦ List.mem_cons_of_mem _ hb
  obtain ⟨hc, hl, h63, hp0, hby⟩ := hN
  have e0 : u64At d e 0 = fieldOf d e 0 := rfl
  have e8 : u64At d e 8 = fieldOf d e 1 := rfl
  have e16 : u64At d e 16 = fieldOf d e 2 := rfl
  have e24 : u64At d e 24 = fieldOf d e 3 := rfl
  have e32 : u64At d e 32 = fieldOf d e 4 := rfl
  have e40 : u64At d e 40 = fieldOf d e 5 := rfl
  refine ⟨hm', ⟨fun i hi ↦ ?_, ?_, ?_⟩, ⟨fun i hi ↦ ?_, ?_, ?_⟩⟩
  · rw [ProverAsm.Model.End.Repr.addr_add]; exact hm' _ (by omega)
  · show u64At _ e 16 = _
    rw [hf 16 (by omega), e16, hl]
    simp [ByteArray.length_toList]
  · show VecBody _ 1 1 _ (u64At _ e 0) (u64At _ e 8) _
    rw [hf 0 (by omega), hf 8 (by omega), e0, e8]
    refine ⟨by rw [hc]; simp [ByteArray.length_toList], by rw [hc]; exact h63, hp0, Nat.mod_one _,
      fun j hj ↦ ?_⟩
    have hj' : j < (fieldOf d e 0) := by rw [hc]; simpa [ByteArray.length_toList] using hj
    have hblk : (BitVec.ofNat 64 (fieldOf d e 1), 1 * fieldOf d e 0) ∈ elemBlocks d e := by
      unfold elemBlocks vecBlock
      simp [show fieldOf d e 0 ≠ 0 by omega]
    have ha : elemAddr (fieldOf d e 1) 1 j = BitVec.ofNat 64 (fieldOf d e 1) + BitVec.ofNat 64 j := by
      unfold elemAddr; rw [Nat.one_mul]
    have hr := restrict_of_mem' (d := d) (hmem _ hblk) (i := j) (by show j < 1 * fieldOf d e 0; omega)
    rw [ha]
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · have hi0 : i = 0 := by omega
      subst hi0
      rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      rw [hr, hby j hj]; rfl
    · exact hr.trans (hby j hj)
  · rw [ProverAsm.Model.End.Repr.addr_add]; exact hm' _ (by omega)
  · show u64At _ e 40 = _
    rw [hf 40 (by omega), e40, h5]
  · show VecBody _ 24 8 _ (u64At _ e 24) (u64At _ e 32) _
    rw [hf 24 (by omega), hf 32 (by omega), e24, e32]
    have hp : (BitVec.ofNat 64 (fieldOf d e 4)).toNat = fieldOf d e 4 := by
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (LibcWitness.wordOf_lt _ _)
    have hb' : VecBody d 24 8 (ProverAsm.Model.End.Repr.ColAt d) (fieldOf d e 3)
        (BitVec.ofNat 64 (fieldOf d e 4)).toNat es := by rw [hp]; exact hb
    have := (streamVec_frame (d' := restrict d ((e, 48) :: elemBlocks d e))
      (p := BitVec.ofNat 64 (fieldOf d e 4)) hb' fun b hb i hi ↦ hag b (hmem b (by
        unfold elemBlocks
        rw [← h5, hp] at hb
        rcases List.mem_append.mp hb with hb | hb
        · exact List.mem_append_left _ (List.mem_append_right _ hb)
        · exact List.mem_append_right _ hb)) i hi).1
    rwa [hp] at this

section
variable {d d' : DataMem}

/-- **The witness's elements in memory that agrees on their blocks and their slots** (the
buffer's first `len` elements): the same elements, their shape, their blocks read alike. -/
theorem witVec_prefix {g : Nat → BitVec 64} {w : List (String × List (List E))}
    (h : WitVec d g w)
    (hag : ∀ b ∈ elemsBlocks d (BitVec.ofNat 64 (g 53).toNat) 0 (g 54).toNat, AgreeAt d d' b.1 b.2)
    (hbuf : AgreeAt d d' (BitVec.ofNat 64 (g 53).toNat) (48 * (g 54).toNat)) :
    SliceAt 48 8 shimRepr.witnessElem d' (g 53).toNat w ∧ WitnessShape d' (g 53).toNat (g 54).toNat ∧
      elemsBlocks d' (BitVec.ofNat 64 (g 53).toNat) 0 (g 54).toNat =
        elemsBlocks d (BitVec.ofNat 64 (g 53).toNat) 0 (g 54).toNat := by
  obtain ⟨⟨hp0, hpal, hbnd, hel⟩, hlen, -, -, hsh⟩ := h
  set p := (g 53).toNat
  set n := (g 54).toNat
  have h48 : ∀ j < n, AgreeAt d d' (BitVec.ofNat 64 p + BitVec.ofNat 64 (48 * j)) 48 :=
    fun j hj i hi ↦ by rw [addr2]; exact hbuf _ (by omega)
  have hblk : ∀ j < n, ∀ b ∈ elemBlocks d (BitVec.ofNat 64 p + BitVec.ofNat 64 (48 * j)),
      AgreeAt d d' b.1 b.2 := fun j hj b hb ↦
    hag b (List.mem_flatMap.mpr ⟨j, List.mem_range'.mpr ⟨j, hj, by omega⟩, hb⟩)
  refine ⟨⟨hp0, hpal, hbnd, fun j hj ↦ ?_⟩, fun j hj ↦ ?_, ?_⟩
  · rw [elem_addr]
    have := hel j hj
    rw [elem_addr] at this
    exact shimRepr.witnessElem_frame this (h48 j (by omega)) (hblk j (by omega))
  · rw [(h48 j hj).field (k := 5) (by omega), (h48 j hj).field (k := 3) (by omega)]
    exact hsh j hj
  · unfold elemsBlocks
    refine List.flatMap_congr fun j hj ↦ ?_
    have hj' : j < n := by have := List.mem_range'.mp hj; omega
    have := hel j (by omega)
    rw [elem_addr] at this
    exact elemBlocks_congr this fun b hb i hi ↦ by
      rcases List.mem_cons.mp hb with rfl | hb
      · exact h48 j hj' i hi
      · exact hblk j hj' b hb i hi

end


/-! ## `push_mut`'s call -/

/-- `push_mut`'s results' words: the witness at `240(%rsp)` (ghosts `52` to `54`). -/
def pushWM : List (Nat × Nat × Nat) := [(0, 248, 52), (0, 256, 53), (0, 264, 54)]

/-- The leaf's writes: the return slot, the element's copy at `16(%rsp)`. -/
def elemLim : List (Nat × Nat × Nat) :=
  [(0, 0, 8), (0, 40, 48), (0, 32, 40), (0, 24, 32), (0, 60, 64), (0, 56, 60), (0, 48, 56),
    (0, 64, 72)]

section
variable [Host] {c : SC}

/-- **`push_mut`** of a stream done into the witness, from a leaf of `A` that copies the element
to `16(%rsp)` (`elemPiece`): the witness one stream longer, at `pushW5`. -/
theorem done_pushW5 (h : SHyp c)
    (hpush : PushMutSpecH ProverX64V3Clmul.Field.Gf264x3F192PushMut2.entryLabel 48 c.rt c.S)
    {A : Cut2} (hrs : A.rs.take 6 = baseRs) (hlab : A.labels = labsIdx)
    (hw52 : slotW 240 (.var 52) ∈ A.words) (hw53 : slotW 248 (.var 53) ∈ A.words)
    (hw54 : slotW 256 (.var 54) ∈ A.words)
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtS c A P g s)
    (hheld : ∀ r b n, 6 ≤ r → (A.envAt c.k g s.data).regions[r]? = some (b, n) → ∀ i < n,
      c.Held (b + BitVec.ofNat 64 i))
    (hD : SDone c g s.data) {S : SState} {s1 : MachineState}
    (hm : Match (A.envAt c.k g s.data) S s1.data)
    (hpc : Stop.Ok (A.envAt c.k g s.data) c.k s1
      (.call ProverX64V3Clmul.Field.Gf264x3F192PushMut2.entryLabel 535))
    {σs : List (Nat × Sym)} (hσ : σs = [(87, .var 87)])
    (hok : callOk2 σs [] pushWM A pushW5 6 S elemLim [(0, 248, 272)] [] = true)
    (hlim : limOk A elemLim = true) (hclim : limOk A [(0, 248, 272)] = true)
    (hcv : (A.dirty ++ elemLim ++ [(0, 248, 272)]).all (covered σs (exOf [] pushWM) A pushW5) = true)
    (hrsp0 : S.reg .rsp = some (.ptr 0 (0 : Nat))) (hrdi0 : S.reg .rdi = some (.ptr 0 (248 : Nat)))
    (hrsi0 : S.reg .rsi = some (.ptr 0 (24 : Nat)))
    (hcp : ∀ t < 48, findWrite 0 (24 + t) S.mem = some (elemPiece t)) :
    Eventually (step1 Host.exe)
      (fun s2 ↦ AtS c pushW5 (PPushW5 c) (gC σs [] pushWM (A.envAt c.k g s.data) s2.data) s2) s1 := by
  subst hσ
  obtain ⟨o, names, prog, byPc, w, k, ke, kv, es, hLS, hwk, ⟨hk, h84, h85⟩, hidx, hle, hesl, h87,
    h39, h38, hkv, h41, h40, hNS, h95, h97, h96, h96a, hcapS, hbody, hG⟩ := hD
  have henv : (A.envAt c.k g s.data).vars = g := rfl
  have := h.rsp
  have hbt := SC.base_toNat h
  have hfsz : fsz = 976 := rfl
  have hw := callOk2_ww hok
  have hfr0 : (A.envAt c.k g s.data).regions[0]? = some (c.base, fsz + 8) :=
    base0 (rs_get hrs (by decide)) hA.fixed s.data _
  have hb0 : (A.envAt c.k g s.data).base 0 = c.base := Env.base_eq hfr0
  have hrdi : reg s1.data .rdi = c.base + BitVec.ofNat 64 248 :=
    leaf_ptr0 (rs_get hrs (by decide)) hA.fixed hm hrdi0
  have hrsi : reg s1.data .rsi = c.base + BitVec.ofNat 64 24 :=
    leaf_ptr0 (rs_get hrs (by decide)) hA.fixed hm hrsi0
  have hk1 : Kept c.m0.dmem s1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have hns : c.A.streams.length < 2 ^ 32 := h.input.2.2.2.2.2.2.2.1.1
  ------------------------------------------------------------------ the witness's buffer
  have hW := hG.wit
  obtain ⟨⟨hp0, hpal, hbnd, hel⟩, h54, hle54, hcap52, hsh⟩ := hW
  have hwc : (g 52).toNat = c.A.streams.length := hG.wcap
  have hk54 : (g 54).toNat = k := by rw [h54, hwk]
  have hcap0 : (g 52).toNat ≠ 0 := by omega
  have hkc : k < (g 52).toNat := by omega
  set Y := nameOpBlocks g ++ hintsBlocks s.data.dmem c.mapA with hYd
  set E := elemsBlocks s.data.dmem (BitVec.ofNat 64 (g 53).toNat) 0 (g 54).toNat with hEd
  set Wb : HeapBlock := (BitVec.ofNat 64 (g 53).toNat, 48 * (g 52).toNat) with hWbd
  set V := vecBlock 1 (g 89).toNat (g 90).toNat with hVd
  set I := innerBlocks s.data.dmem (g 96) 0 (g 97).toNat with hId
  set Bs := vecBlock 24 (g 95).toNat (g 96).toNat with hBsd
  have hWbv : vecBlock 48 (g 52).toNat (g 53).toNat = [Wb] := by
    unfold vecBlock; simp only [hcap0, ↓reduceIte]; rfl
  have hwb : wBlocks s.data.dmem (g 53).toNat (g 54).toNat (g 52).toNat = E ++ [Wb] := by
    unfold wBlocks; rw [hWbv]
  have htodo : nameOpBlocks g ++ hintsBlocks s.data.dmem c.mapA ++
      wBlocks s.data.dmem (g 53).toNat (g 54).toNat (g 52).toNat ++ (V ++ I ++ Bs) =
      Y ++ (E ++ [Wb]) ++ (V ++ I ++ Bs) := by rw [hwb]
  have hbase := hG.base
  rw [htodo] at hbase
  obtain ⟨-, ⟨σ0, hn0, ht0, -⟩, -, -, -⟩ := hbase
  have hnd : (Y ++ (E ++ [Wb]) ++ (V ++ I ++ Bs)).Nodup := ht0.1
  have hWb : Wb ∈ Y ++ (E ++ [Wb]) ++ (V ++ I ++ Bs) :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_singleton_self _)))
  have hWbl := (ht0.2 Wb hWb).1
  have hWbm := hn0.2.1.2.2 Wb hWbl
  have hpt : (BitVec.ofNat 64 (g 53).toNat).toNat = (g 53).toNat := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (g 53).isLt
  have hpnw : (g 53).toNat + 48 * (g 52).toNat < 2 ^ 64 := by
    have h' : (BitVec.ofNat 64 (g 53).toNat).toNat + 48 * (g 52).toNat < 2 ^ 64 :=
      hWbm.2.2.2.2.2
    rwa [hpt] at h'
  set slotA : BitVec 64 := BitVec.ofNat 64 (g 53).toNat + BitVec.ofNat 64 (48 * k) with hslotd
  have hslotnw : NoWrap slotA 48 := by
    unfold NoWrap
    rw [hslotd, toNat_add_ofNat _ _ (by omega), hpt]
    omega
  have hslot_eq : ∀ t, slotA + BitVec.ofNat 64 t = Wb.1 + BitVec.ofNat 64 (48 * k + t) := fun t ↦
    ProverAsm.Model.End.Repr.addr_add _ _ _
  let T : BitVec 64 → Prop := fun a ↦ InRange slotA 48 a
  have hT : ∀ a, T a → c.rc.Fresh a := fun a ha ↦ by
    obtain ⟨t, ht, rfl⟩ := ProverX64V3Clmul.Shim.inRange_exists hslotnw ha
    rw [hslot_eq]
    exact (ht0.2 Wb hWb).2.1 _ (by show 48 * k + t < 48 * (g 52).toNat; omega)
  have hnotT : ∀ b ∈ Y ++ (E ++ [Wb]) ++ (V ++ I ++ Bs), b ≠ Wb → ∀ i < b.2,
      ¬ T (b.1 + BitVec.ofNat 64 i) := fun b hb hne i hi hT' ↦ by
    obtain ⟨t, ht, he⟩ := ProverX64V3Clmul.Shim.inRange_exists hslotnw hT'
    rw [hslot_eq] at he
    exact live_apart hn0.2.1 (ht0.2 b hb).1 hWbl hne hi
      (show 48 * k + t < 48 * (g 52).toNat by omega) he
  have hnd1 : (Y ++ (E ++ [Wb])).Nodup := (List.nodup_append.mp hnd).1
  have hnd2 : (E ++ [Wb]).Nodup := (List.nodup_append.mp hnd1).2.1
  have hWbL : Wb ∈ Y ++ (E ++ [Wb]) := List.mem_append_right _ (List.mem_append_right _
    (List.mem_singleton_self _))
  have hne_Y : ∀ b ∈ Y, b ≠ Wb := fun b hb he ↦
    List.disjoint_of_nodup_append hnd1 hb (he ▸ List.mem_append_right _ (List.mem_singleton_self _))
  have hne_E : ∀ b ∈ E, b ≠ Wb := fun b hb he ↦
    List.disjoint_of_nodup_append hnd2 hb (he ▸ List.mem_singleton_self _)
  have hne_M : ∀ b ∈ V ++ I ++ Bs, b ≠ Wb := fun b hb he ↦
    List.disjoint_of_nodup_append hnd hWbL (he ▸ hb)
  -- The leaf keeps the witness's header.
  have hlimO : ∀ o, 72 ≤ o → o < fsz + 8 →
      ¬ InLim (A.envAt c.k g s.data) elemLim (c.base + BitVec.ofNat 64 o) := fun o h8 ho ↦
    frame_not_lim h hrs hA.fixed (by decide) ho (by
      intro q hq
      simp only [elemLim, List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only <;> omega)
  have hA0 : A.rs[0]? = some (17, fsz + 8) := rs_get hrs (by decide)
  have hfsel : ∀ (d : DataMem), (∀ i, 248 ≤ i → i < 272 →
      d.get? (c.base + BitVec.ofNat 64 i) = s.data.dmem.get? (c.base + BitVec.ofNat 64 i)) →
      fieldOf d (c.base + BitVec.ofNat 64 248) 0 = (g 52).toNat ∧
        fieldOf d (c.base + BitVec.ofNat 64 248) 1 = (g 53).toNat ∧
        fieldOf d (c.base + BitVec.ofNat 64 248) 2 = (g 54).toNat := fun d hd ↦ by
    rw [fieldOf_frame d 248 1, fieldOf_frame d 248 2]
    refine ⟨frame_field (A := A) (X := 240) hA0 hA hw52 fun i hi ↦ hd _
        (by simp only [slot]; omega) (by simp only [slot]; omega),
      frame_field (A := A) (X := 248) hA0 hA hw53 fun i hi ↦ hd _
        (by simp only [slot]; omega) (by simp only [slot]; omega),
      frame_field (A := A) (X := 256) hA0 hA hw54 fun i hi ↦ hd _
        (by simp only [slot]; omega) (by simp only [slot]; omega)⟩
  -- The element's 48 bytes at `16(%rsp)`.
  have hsrc : BytesAt s1.data.dmem (c.base + BitVec.ofNat 64 24) (elemBytes g) := fun t ht ↦ by
    have ht' : t < 48 := elemBytes_length g ▸ ht
    rw [ProverAsm.Model.End.Repr.addr_add, hm.mem 0 c.base (fsz + 8) hfr0 (24 + t) (by omega)]
    unfold memByte
    rw [hcp t ht']
    show some (byteOf ((elemPiece t).1.eval (A.envAt c.k g s.data)) (elemPiece t).2) = _
    rw [elemPiece_byte _ ht', elemBytes_get g ht]
    rfl
  refine plain_call h hrs hlab hA hG.base hheld hm hpc hw hlim hrsp0
    (fun σ ↦ hpush σ (elemBytes g)) rfl (res := []) (resM := pushWM) hok (by decide) rfl rfl hcv
    hclim (by decide) (T := T) hT (fun _ ↦ [])
    (fun σ hn ht hpre hdf hkp hrsp hsame hag ↦ ?_) fun σ d2 hb1 hsame hb2 hfr hblk _ hq ↦ ?_
  · ------------------------------------------------------------------ the precondition, the post
    obtain ⟨f0, f1, f2⟩ := hfsel s1.data.dmem fun i h1 h2 ↦ hsame _ (hlimO i (by omega) (by omega))
    rw [htodo] at ht
    have hWbl1 : Wb ∈ σ.live := (ht.2 Wb hWb).1
    have hWbm1 := hn.2.1.2.2 Wb hWbl1
    have hfresh : ∀ i < 48 * (g 52).toNat, c.rc.Fresh (Wb.1 + BitVec.ofNat 64 i) := (ht.2 Wb hWb).2.1
    obtain ⟨hmV, hnwV, hapV, hnoV, hgV⟩ :=
      obj_frame h hn hkp hrsp (o := 248) (n := 24) (by decide) (by decide) (by decide)
    obtain ⟨-, hnwR, hapR, hnoR, hgR⟩ :=
      obj_frame h hn hkp hrsp (o := 24) (n := 48) (by decide) (by decide) (by decide)
    have hnwB : NoWrap Wb.1 Wb.2 := hWbm1.2.1
    have hnwS : NoWrap (rspOf s1.data - BitVec.ofNat 64 c.S) (c.S + 8) := by
      unfold NoWrap
      rw [hrsp, BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    have hfrB : ∀ {o n : Nat}, 0 < n → o + n ≤ fsz + 8 →
        Apart (c.base + BitVec.ofNat 64 o) n Wb.1 Wb.2 :=
      fun hn0' hon ↦ apart_of_bytes (by unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega)
        hnwB hn0' (by show 0 < 48 * (g 52).toNat; omega) fun i hi hin ↦
          (held_inFrame h (inFrame_of h hn0' hon hin)).not_fresh (hfresh i hi)
    have hBS : Apart Wb.1 Wb.2 (rspOf s1.data - BitVec.ofNat 64 c.S) (c.S + 8) :=
      apart_symm (apart_of_bytes hnwS hnwB (by omega) (by show 0 < 48 * (g 52).toNat; omega)
        fun i hi hin ↦ scratchRet_not_fresh h hrsp hin (hfresh i hi))
    refine ⟨⟨⟨hdf, hpre, fun q hq ↦ ?_, ?_⟩, elemBytes_length g, by rw [hrsi]; exact hsrc, ?_, ?_,
      ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp only [Callees.objAddrs, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hq
      subst hq
      rw [hrdi]
      exact ⟨hmV, hnwV, hapV, hnoV, hgV⟩
    · simp only [Callees.objAddrs, List.map_cons, List.map_nil]
      exact List.pairwise_singleton _ _
    · rw [hrdi, f0, f2]; omega
    · rw [hrdi, f0]; omega
    · rw [hrdi, f0, f1]; exact hWbl1
    · -- The four regions apart.
      rw [hrsi, hrdi, f0, f1]
      refine ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr
        ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩⟩⟩⟩
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl
        exacts [hnwR, hnwB, hnwV, hnwS]
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
        rcases hr with rfl | rfl | rfl
        · exact hfrB (o := 24) (n := 48) (by decide) (by decide)
        · dsimp only
          unfold Apart
          rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
          omega
        · exact hapR
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
        rcases hr with rfl | rfl
        · exact apart_symm (hfrB (o := 248) (n := 24) (by decide) (by decide))
        · exact hBS
      · simp only [List.mem_singleton] at hr
        subst hr
        exact hapV
    · rintro q ⟨r, hr, hq⟩
      simp only [List.mem_singleton] at hr
      subst hr
      rw [hrsi] at hq
      obtain ⟨t, ht', rfl⟩ := ProverX64V3Clmul.Shim.inRange_exists hnwR hq
      exact hnoR t ht'
    · rw [hrsi]; exact hgR
    · -- The post: `push_mut` writes the header and the slot, allocates nothing.
      rintro m' ⟨hdf', σ', hrp, hng, hlive, -, -, -, -, hH⟩
      refine ⟨hdf', hH, σ', _, hrp, fun a ha ↦ ?_, hng, by rw [hlive]; rfl, List.nodup_nil,
        fun _ hb ↦ (List.not_mem_nil hb).elim⟩
      rcases ha with ha | ha
      · refine .inl ⟨(0, 248, 272), by simp, c.base, fsz + 8, hfr0, ?_⟩
        have hx : (c.base + BitVec.ofNat 64 248).toNat = c.base.toNat + 248 :=
          toNat_add_ofNat _ _ (by omega)
        rw [hrdi, inRange_iff (by omega), hx] at ha
        exact ⟨by simp only; omega, by simp only; omega⟩
      · refine .inr ?_
        rw [hrdi, f1, f2, hk54] at ha
        exact ha
  · ------------------------------------------------------------------ `pushW5`'s facts
    obtain ⟨hdf', σ', hrp, hng, hlive, hf0, hf1, hf2, hby, hH⟩ := hq
    obtain ⟨f0, f1, f2⟩ := hfsel s1.data.dmem fun i h1 h2 ↦ hsame _ (hlimO i (by omega) (by omega))
    rw [hrdi] at hf0 hf1 hf2 hby
    rw [f1, f2, hk54, ← hslotd] at hby
    rw [f2, hk54] at hf2
    rw [f0] at hf0
    rw [f1] at hf1
    rw [htodo] at hblk hb2
    have hkd : Kept c.m0.dmem d2.dmem := hk1.trans hrp.1.2
    have hhdr : AgreeAt s.data.dmem d2.dmem c.mapA 48 := fun i hi ↦ by
      show d2.dmem.get? (c.base + BitVec.ofNat 64 (slot 608) + BitVec.ofNat 64 i) =
        s.data.dmem.get? (c.base + BitVec.ofNat 64 (slot 608) + BitVec.ofNat 64 i)
      rw [ProverAsm.Model.End.Repr.addr_add]
      exact frame_keep2 h hrs hA.fixed (by decide) (by decide) hfr (by simp only [slot]; omega)
        (fun q hq ↦ by
          simp only [elemLim, List.mem_cons, List.mem_nil_iff, or_false] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [slot] <;> omega)
        (fun q hq ↦ by simp only [List.mem_singleton] at hq; subst hq; simp only [slot]; omega)
    have hkeep : ∀ b ∈ Y ++ (E ++ [Wb]) ++ (V ++ I ++ Bs), b ≠ Wb →
        AgreeAt s.data.dmem d2.dmem b.1 b.2 := fun b hb hne i hi ↦ hblk b hb i hi (hnotT b hb hne i hi)
    have hYag : ∀ b ∈ Y, AgreeAt s.data.dmem d2.dmem b.1 b.2 := fun b hb ↦
      hkeep b (List.mem_append_left _ (List.mem_append_left _ hb)) (hne_Y b hb)
    have hEag : ∀ b ∈ E, AgreeAt s.data.dmem d2.dmem b.1 b.2 := fun b hb ↦
      hkeep b (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hb)))
        (hne_E b hb)
    have hMag : ∀ b ∈ V ++ I ++ Bs, AgreeAt s.data.dmem d2.dmem b.1 b.2 := fun b hb ↦
      hkeep b (List.mem_append_right _ hb) (hne_M b hb)
    have hbufK : AgreeAt s.data.dmem d2.dmem (BitVec.ofNat 64 (g 53).toNat) (48 * (g 54).toNat) :=
      fun i hi ↦ hblk Wb hWb i (by show i < 48 * (g 52).toNat; omega) fun hT' ↦ by
        obtain ⟨t, ht, he⟩ := ProverX64V3Clmul.Shim.inRange_exists hslotnw hT'
        rw [hslot_eq] at he
        simp only [hWbd] at he
        have := congrArg BitVec.toNat he
        rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
        omega
    -- The slot's words: the element's.
    have hsf : ∀ i < 6, fieldOf d2.dmem slotA i = (g ([89, 90, 91, 95, 96, 97].getD i 0)).toNat :=
      fun i hi ↦ by
        unfold fieldOf
        exact wordOf_bytes fun t ht ↦ by
          rw [ProverAsm.Model.End.Repr.addr_add, hby (8 * i + t) (by rw [elemBytes_length]; omega),
            elemBytes_get, show (8 * i + t) / 8 = i by omega, show (8 * i + t) % 8 = t by omega]
    have s0 : fieldOf d2.dmem slotA 0 = (g 89).toNat := hsf 0 (by decide)
    have s1' : fieldOf d2.dmem slotA 1 = (g 90).toNat := hsf 1 (by decide)
    have s2 : fieldOf d2.dmem slotA 2 = (g 91).toNat := hsf 2 (by decide)
    have s3 : fieldOf d2.dmem slotA 3 = (g 95).toNat := hsf 3 (by decide)
    have s4 : fieldOf d2.dmem slotA 4 = (g 96).toNat := hsf 4 (by decide)
    have s5 : fieldOf d2.dmem slotA 5 = (g 97).toNat := hsf 5 (by decide)
    -- The name and the stream in `d2`.
    have hNS2 : NameStr d2.dmem (g 89).toNat (g 90).toNat (g 91).toNat
        names[(c.A.streams[k]!).1]! :=
      hNS.frame fun t ht ↦ by
        have hcap0' : (g 89).toNat ≠ 0 := by have := hNS.1; omega
        exact hMag (BitVec.ofNat 64 (g 90).toNat, 1 * (g 89).toNat)
          (List.mem_append_left _ (List.mem_append_left _ (by rw [hVd]; unfold vecBlock; simp [hcap0'])))
          t (by have := hNS.1; omega)
    obtain ⟨hbody2, hI2⟩ := streamVec_frame (d' := d2.dmem) (p := g 96) hbody fun b hb ↦ by
      refine hMag b ?_
      rcases List.mem_append.mp hb with hb | hb
      · refine List.mem_append_left _ (List.mem_append_right _ ?_)
        rw [hId, h97, ← hesl]; exact hb
      · exact List.mem_append_right _ hb
    have h96o : BitVec.ofNat 64 (g 96).toNat = g 96 := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hmS : Mapped d2.dmem slotA 48 := fun i hi ↦ by
      rw [hby i (by rw [elemBytes_length]; exact hi)]; rfl
    have hel2 : shimRepr.witnessElem d2.dmem slotA (names[(c.A.streams[k]!).1]!, es) :=
      witnessElem_of hmS (by rw [s0, s1', s2]; exact hNS2) (by rw [s5, h97, hesl])
        (by rw [s3, s4]; exact hbody2)
    have hEl : elemBlocks d2.dmem slotA = V ++ I ++ Bs := by
      unfold elemBlocks
      rw [s0, s1', s3, s4, s5, h96o, h97, ← hesl, hI2, hesl, ← h97]
    -- The witness's old elements.
    obtain ⟨hsl2, hsh2, hEeq⟩ := witVec_prefix (d' := d2.dmem) hG.wit hEag hbufK
    rw [hk54] at hsh2 hEeq
    have hwb2 : wBlocks d2.dmem (g 53).toNat (k + 1) (g 52).toNat = E ++ (V ++ I ++ Bs) ++ [Wb] := by
      unfold wBlocks
      rw [hWbv]
      have e1 : elemsBlocks d2.dmem (BitVec.ofNat 64 (g 53).toNat) 0 (k + 1) =
          elemsBlocks d2.dmem (BitVec.ofNat 64 (g 53).toNat) 0 k ++ elemBlocks d2.dmem slotA := by
        unfold elemsBlocks
        rw [List.range'_concat, List.flatMap_append, List.flatMap_singleton, Nat.zero_add,
          Nat.one_mul]
      rw [e1, hEeq, hEl, hEd, hk54]
    -- The ghosts after the call.
    have hwd : ∀ o, 8 ≤ o → o + 8 ≤ fsz + 8 →
        (word d2.dmem (c.base + BitVec.ofNat 64 o)).toNat =
          fieldOf d2.dmem (c.base + BitVec.ofNat 64 o) 0 := fun o h8 ho ↦ by
      rw [fieldOf_zero]
      exact word_toNat' fun i hi ↦ by
        rw [ProverAsm.Model.End.Repr.addr_add]; exact hkd _ (held_frame h (by omega)).1
    have henv' : ∀ i, i ≠ 52 → i ≠ 53 → i ≠ 54 →
        gC [(87, .var 87)] [] pushWM (A.envAt c.k g s.data) d2 i = g i := fun i a1 a2 a3 ↦ by
      rw [gC_sv rfl (by simp [pushWM, a1.symm, a2.symm, a3.symm])]
      unfold sv
      by_cases e87 : i = 87
      · subst e87; rfl
      rw [lookup_none (by simp; omega)]
      rfl
    have g52 : gC [(87, .var 87)] [] pushWM (A.envAt c.k g s.data) d2 52 = g 52 := by
      apply BitVec.eq_of_toNat_eq
      rw [gC_mem (q := (0, 248, 52)) rfl rfl, hb0, hwd 248 (by omega) (by omega), hf0]
    have g53 : gC [(87, .var 87)] [] pushWM (A.envAt c.k g s.data) d2 53 = g 53 := by
      apply BitVec.eq_of_toNat_eq
      rw [gC_mem (q := (0, 256, 53)) rfl rfl, hb0, hwd 256 (by omega) (by omega),
        show (256 : Nat) = 248 + 8 * 1 from rfl, ← fieldOf_frame d2.dmem 248 1, hf1]
    have g54 : (gC [(87, .var 87)] [] pushWM (A.envAt c.k g s.data) d2 54).toNat = k + 1 := by
      rw [gC_mem (q := (0, 264, 54)) rfl rfl, hb0, hwd 264 (by omega) (by omega),
        show (264 : Nat) = 248 + 8 * 2 from rfl, ← fieldOf_frame d2.dmem 248 2, hf2]
    have e : ∀ i, i ≠ 52 → i ≠ 53 → i ≠ 54 →
        gC [(87, .var 87)] [] pushWM (A.envAt c.k g s.data) d2 i = g i := henv'
    -- The witness with the stream.
    have hW2 : WitVec d2.dmem (gC [(87, .var 87)] [] pushWM (A.envAt c.k g s.data) d2)
        (w ++ [(names[(c.A.streams[k]!).1]!, es)]) := by
      obtain ⟨-, -, ⟨-, hel'⟩⟩ := hsl2
      refine ⟨⟨by rw [g53]; exact hp0, by rw [g53]; exact hpal, ⟨?_, fun i hi ↦ ?_⟩⟩, ?_, ?_, ?_,
        fun i hi ↦ ?_⟩
      · rw [g53, List.length_append, List.length_singleton]; omega
      · rw [g53]
        rw [List.length_append, List.length_singleton] at hi
        by_cases hik : i < k
        · rw [List.getElem_append_left (by omega)]
          exact hel' i (by omega)
        · have hi' : i = k := by omega
          subst hi'
          rw [List.getElem_append_right (by omega)]
          simp only [hwk, Nat.sub_self, List.getElem_singleton]
          rw [elem_addr]
          exact hel2
      · rw [g54, List.length_append, List.length_singleton, hwk]
      · rw [g54, g52]; omega
      · rw [g52]; exact hcap52
      · rw [g53]
        rw [g54] at hi
        by_cases hik : i < k
        · exact hsh2 i hik
        · have hi' : i = k := by omega
          subst hi'
          show fieldOf d2.dmem slotA 5 ≤ fieldOf d2.dmem slotA 3
          rw [s5, s3]; omega
    -- `SBase` with the stream among the witness's blocks.
    have hb2' : SBase c (Y ++ (E ++ (V ++ I ++ Bs) ++ [Wb]) ++ []) d2 := by
      refine SBase.perm ?_ hb2
      rw [List.append_nil, List.append_nil, List.append_assoc Y]
      refine List.Perm.append_left Y ?_
      rw [List.append_assoc E [Wb], List.append_assoc E (V ++ I ++ Bs) [Wb]]
      exact List.Perm.append_left E List.perm_append_comm
    obtain ⟨hM2, hHB⟩ := MapHolds.frame hG.map hhdr (ctrl_agree hG.base.2.2.2.2 hb2'.2.2.2.2 hG.stat)
      fun b hb i hi ↦ hYag b (List.mem_append_right _ hb) i hi
    obtain ⟨hN2, hO2⟩ := namesOps_frame hG.base hb2' hG.names hG.ops fun b hb ↦
      hYag b (List.mem_append_left _ hb)
    have hG2 : GCore c (gC [(87, .var 87)] [] pushWM (A.envAt c.k g s.data) d2) d2 names prog byPc
        (w ++ [(names[(c.A.streams[k]!).1]!, es)]) [] := by
      refine ⟨?_, ?_, ?_, hM2, hW2, fun h0 ↦ ?_, by rw [g52]; exact hwc⟩
      · rw [nameOpBlocks_eq (e 30 (by decide) (by decide) (by decide))
          (e 31 (by decide) (by decide) (by decide)) (e 33 (by decide) (by decide) (by decide))
          (e 34 (by decide) (by decide) (by decide)), g52, g53, g54, hHB, hwb2]
        exact hb2'
      · unfold NamesVec at hN2 ⊢
        rw [e 30 (by decide) (by decide) (by decide), e 31 (by decide) (by decide) (by decide),
          e 32 (by decide) (by decide) (by decide)]
        exact hN2
      · unfold OpsVec at hO2 ⊢
        rw [e 33 (by decide) (by decide) (by decide), e 34 (by decide) (by decide) (by decide),
          e 35 (by decide) (by decide) (by decide)]
        exact hO2
      · rw [hhdr.field (k := 0) (by omega)]
        exact hG.stat (by rw [← hhdr.field (k := 1) (by omega)]; exact h0)
    refine ⟨o, names, prog, byPc, w ++ [(names[(c.A.streams[k]!).1]!, es)], k, ke, kv, hLS,
      ⟨hk, ?_, ?_⟩, ?_, hle, ?_, ?_, hkv, ?_, ?_, hG2⟩
    · rw [e 84 (by decide) (by decide) (by decide)]; exact h84
    · rw [e 85 (by decide) (by decide) (by decide)]; exact h85
    · rw [e 87 (by decide) (by decide) (by decide)]; exact h87
    · rw [e 39 (by decide) (by decide) (by decide)]; exact h39
    · rw [e 38 (by decide) (by decide) (by decide)]; exact h38
    · rw [e 41 (by decide) (by decide) (by decide)]; exact h41
    · rw [e 40 (by decide) (by decide) (by decide)]; exact h40


/-! ## The streams done -/

/-- The stream's value counts from the `n`th: none. -/
theorem lensOf_end {k ke : Nat} (hle : ke + (c.A.streams[k]!).2 ≤ c.A.entries.length) :
    lensOf c k ke (c.A.streams[k]!).2 = [] := by
  unfold lensOf
  apply List.drop_eq_nil_of_le
  simp only [List.length_take, List.length_drop]
  have := hle
  omega

/-- **The last entry pushed** (`8 n = 8 + RBP`): the stream done, at `pushE`. -/
theorem pushE_done {g : Nat → BitVec 64} {s : MachineState} (hA : AtS c pushE (PPushE c) g s)
    (hc : ((SBool.cmp .eq .W64 (.bin .mul .W64 (.var 87) (.lit 8))
      (.bin .add .W64 (.lit 8) (.var 92))).not).eval (pushE.envAt c.k g s.data) = false) :
    SDone c g s.data := by
  obtain ⟨o, names, prog, byPc, w, k, ke, kv, j, es, hLE, hj, hkv, h41, h40, h97, ⟨hk, h84, h85⟩,
    hidx, hle, hes, h87, h92, h39, h38, hNS, h95, h96, h96a, hcapS, hbody, hG⟩ := hA.p
  have he : BinOp.apply .mul .W64 (g 87) (BitVec.ofNat 64 8) =
      BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g 92) := condEq hc
  simp only [BinOp.apply, low_W64, ext_W64] at he
  have hx := congrArg BitVec.toNat he
  rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat, h87, h92,
    Nat.mod_eq_of_lt (show 8 < 2 ^ 64 by decide),
    Nat.mod_eq_of_lt (show (c.A.streams[k]!).2 * 8 < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 8 + 8 * j < 2 ^ 64 by omega)] at hx
  have hjn : j + 1 = (c.A.streams[k]!).2 := by omega
  obtain ⟨hwk, hlead⟩ := hLE
  rw [hjn, lensOf_end hle, entriesAt_nil] at hlead
  exact ⟨o, names, prog, byPc, w, k, ke, kv, es,
    ⟨by rw [List.length_append, List.length_singleton, hwk], hlead⟩, hwk, ⟨hk, h84, h85⟩, hidx,
    hle, by omega, h87, h39, h38, hkv, h41, h40, hNS, h95, by omega, h96, h96a, hcapS, hbody, hG⟩

/-- **A stream with no value count**: done at once, at `sVec`. -/
theorem sVec_done {g : Nat → BitVec 64} {s : MachineState} (hA : AtS c sVec (PSVec c) g s)
    (hc0 : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 87) (.var 87)) (.lit 0)).eval
      (sVec.envAt c.k g s.data) = true) :
    SDone c g s.data := by
  obtain ⟨o, names, prog, byPc, w, k, ke, kv, hLE, ⟨hk, h84, h85⟩, hidx, h87, hle, h39, h38, hkv,
    h41, h40, hNS, h95, h97, h96, h96a, hcapS, hG⟩ := hA.p
  have h0 : g 87 = BitVec.ofNat 64 0 := (and_self_eq0 hc0).mpr rfl
  have hn0 : (c.A.streams[k]!).2 = 0 := by rw [← h87, h0]; rfl
  obtain ⟨hwk, hlead⟩ := hLE
  have hl0 : lensOf c k ke 0 = [] := by rw [← hn0]; exact lensOf_end hle
  rw [hl0, entriesAt_nil] at hlead
  have e0 : innerBlocks s.data.dmem (g 96) 0 (g 97).toNat = [] := by rw [h97]; rfl
  refine ⟨o, names, prog, byPc, w, k, ke, kv, [],
    ⟨by rw [List.length_append, List.length_singleton, hwk], hlead⟩, hwk, ⟨hk, h84, h85⟩, hidx,
    hle, by rw [hn0]; rfl, h87, h39, h38, hkv, h41, h40, hNS, h95, by rw [h97, hn0], h96, h96a, hcapS,
    ⟨Nat.zero_le _, by omega, fun h0' ↦ h96 (BitVec.eq_of_toNat_eq (by simpa using h0')), h96a,
      fun j hj ↦ absurd hj (Nat.not_lt_zero _)⟩, ?_⟩
  rw [e0, List.append_nil]
  exact hG

end

end

end ProverX64V3Clmul.Shim.Start
