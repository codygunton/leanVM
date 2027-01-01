module

public import ProverAsm.Witness.Commit
public import ProverAsm.Commit.X64.RunLayers.Driver.SpecFrozen
import ProverAsm.Heavy

/-!
# The frozen `RunLayersPre` does not give the stack arguments without wrap

`frozenPre_not_argsWrap`: `run_layers_spec_frozen`'s hypothesis `hArgsWrap` is false at `S = 0`. The state `mW` meets
the frozen `RunLayersPre 0` and its stack arguments wrap. It is the state of `Witness/Commit.lean`'s `runLayers_pre`
(`sRl`, the same arguments `aRl`) with RSP at `2^64 - 8`, the return address in the top 8 bytes and the six stack
arguments from address `0` (`dW`). There the arguments replace the runtime's GOT slots, which the frozen precondition
does not read. The frozen precondition maps the stack arguments (`Mapped`) but does not ask that they do not wrap.
-/

namespace ProverAsm.Witness.RunLayersFrozen

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open XmssAsm.Witness ProverAsm.Witness.Commit

attribute [local instance] ProverAsm.Witness.Commit.labels

@[expose] public section

/-- RSP: the top 8 bytes hold the return address. -/
abbrev rspW : BitVec 64 := BitVec.ofNat 64 (2 ^ 64 - 8)

/-- The six stack arguments, from address `0`: `num_ntts = 1`, then `0` (`first_layer`, `outer_log`, `sub_idx`, no live
rows, their length). -/
def argEnts : List Ent := (List.range 6).map fun k => (BitVec.ofNat 64 (8 * k), 8, w (if k = 0 then 1 else 0))

/-- The return address and the arguments. -/
def topEnts : List Ent := (rspW, 8, w 0) :: argEnts

/-- The witness's memory with them. -/
def dW : DataMem := storeAll dm topEnts

/-- The state: `sRl`'s registers but RSP, and that memory. -/
def mW : MachineData :=
  { fsBase := 0, regs := { rsp := UInt64.ofBitVec rspW, rdi := UInt64.ofBitVec nttP, rsi := 0x20000, rdx := 2,
              rcx := 0, r8 := 0, r9 := 1 },
    dmem := dW }

end

public section

theorem topEnts_len : ∀ e ∈ topEnts, e.2.2.length = e.2.1 := by unfold topEnts argEnts; decide

theorem topEnts_lay : LayOk (topEnts.map fun e ↦ (e.1, e.2.1)) := by unfold topEnts argEnts; decide

theorem hold_top {e : Ent} (he : e ∈ topEnts) : HoldsAt dW e.1 e.2.2 :=
  holdsAt_storeAll topEnts dm topEnts_len topEnts_lay e he

theorem mem_arg {j : Nat} (hj : j < 6) : (BitVec.ofNat 64 (8 * j), 8, w (if j = 0 then 1 else 0)) ∈ topEnts :=
  List.mem_cons_of_mem _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)

/-- The witness's memory holds bytes below `2^62` only. -/
theorem dm_low {q : BitVec 64} (h : (dm.get? q).isSome) : q.toNat < 2 ^ 62 := by
  have hl : ∀ r ∈ lay, r.1.toNat + r.2 ≤ 2 ^ 62 := by decide +kernel
  by_contra hc
  have hn : dm.get? q = none := by
    unfold dm
    rw [get?_storeAll_out q ents {} fun e he i hi he' ↦ ?_]
    · simp
    have hm : (e.1, e.2.1) ∈ lay := lay_eq ▸ List.mem_map.mpr ⟨e, he, rfl⟩
    have hr := hl _ hm
    rw [ents_len e he] at hi
    simp only at hr
    have e1 : (e.1 + BitVec.ofNat 64 i).toNat = e.1.toNat + i := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
    rw [← he', e1] at hc
    omega
  rw [hn] at h
  exact absurd h (by simp)

/-- **The new memory keeps every byte of the witness's from `48` on**: below, the arguments replace the runtime's GOT
slots, which the frozen precondition does not read. -/
theorem ext {q : BitVec 64} {b : UInt8} (h : dm.get? q = some b) (hq : 48 ≤ q.toNat) : dW.get? q = some b := by
  have hr := dm_low (q := q) (by rw [h]; rfl)
  have hb : ∀ e ∈ topEnts, e.2.1 = 8 ∧ (e.1.toNat = 2 ^ 64 - 8 ∨ e.1.toNat + 8 ≤ 48) := by
    unfold topEnts argEnts; decide
  unfold dW
  rw [get?_storeAll_out q topEnts dm fun e he i hi he' ↦ ?_]
  · exact h
  obtain ⟨h8, hc⟩ := hb e he
  rw [topEnts_len e he, h8] at hi
  have e1 : (e.1 + BitVec.ofNat 64 i).toNat = e.1.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (by rcases hc with hc | hc <;> omega)]
  rw [← he', e1] at hr hq
  omega

theorem addr_add {a : BitVec 64} {i n : Nat} (hi : i < n) (hw : a.toNat + n ≤ 2 ^ 64) :
    (a + BitVec.ofNat 64 i).toNat = a.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]

theorem bytes_ext {a : BitVec 64} {bs : List UInt8} (h : BytesAt dm a bs) (ha : 48 ≤ a.toNat)
    (hw : a.toNat + bs.length ≤ 2 ^ 64) : BytesAt dW a bs := fun i hi =>
  ext (h i hi) (by rw [addr_add hi hw]; omega)

theorem mapped_ext {a : BitVec 64} {n : Nat} (h : Mapped dm a n) (ha : 48 ≤ a.toNat) (hw : a.toNat + n ≤ 2 ^ 64) :
    Mapped dW a n := fun i hi => by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h i hi)
  rw [ext hb (by rw [addr_add hi hw]; omega)]
  rfl

theorem usize_ext {a : BitVec 64} {n : Nat} (h : UsizeAt dm a n) (ha : 48 ≤ a.toNat) (hw : a.toNat + 8 ≤ 2 ^ 64) :
    UsizeAt dW a n := ⟨h.1, bytes_ext h.2 ha (by rw [NativeRustc.length_wordBytes]; exact hw)⟩

theorem ks_ext {a : BitVec 64} {xs : List LeanVM.Parameters.K} (h : KsAt dm a xs) (ha : 48 ≤ a.toNat) : KsAt dW a xs :=
  ⟨h.1, bytes_ext h.2 ha (by rw [ProverAsm.Contract.Commit.length_flatMap_toBytes]; exact h.1)⟩

theorem vecAt_ext {a p : BitVec 64} {n : Nat} (h : VecAt dm a p n) (ha : 48 ≤ a.toNat) (hw : a.toNat + 24 ≤ 2 ^ 64) :
    VecAt dW a p n := by
  obtain ⟨cap, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have e8 : (off a 8).toNat = a.toNat + 8 := addr_add (n := 24) (by decide) hw
  have e16 : (off a 16).toNat = a.toNat + 16 := addr_add (n := 24) (by decide) hw
  exact ⟨cap, usize_ext h1 ha (by omega), usize_ext h2 (by omega) (by omega), usize_ext h3 (by omega) (by omega),
    h4, h5, h6, h7⟩

theorem nttAt_W : NttAt dW nttP nttEv nttTb 1 := by
  obtain ⟨⟨v, k⟩, v2, k2⟩ := nttAt_dm
  exact ⟨⟨vecAt_ext v (by decide) (by decide), ks_ext k (by decide)⟩, vecAt_ext v2 (by decide) (by decide),
    ks_ext k2 (by decide)⟩

/-- A region of the witness's memory is apart from the top 8 bytes. -/
theorem low_apart {a : BitVec 64} {n : Nat} (hm : Mapped dm a n) (hw : NoWrap a n) (hn : 0 < n) : Apart a n rspW 8 := by
  have h := dm_low (hm (n - 1) (by omega))
  have e : (a + BitVec.ofNat 64 (n - 1)).toNat = a.toNat + (n - 1) := by
    unfold NoWrap at hw
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n - 1 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
  rw [e] at h
  unfold Apart
  left
  rw [show rspW.toNat = 2 ^ 64 - 8 from rfl]
  omega

theorem arg_word {j : Nat} (hj : j < 6) : wordOf dW (BitVec.ofNat 64 (8 * j)) 8 = if j = 0 then 1 else 0 := by
  rw [(ProverAsm.Witness.TranscriptTier.wordAt8 (hold_top (mem_arg hj))).2]
  split <;> rfl

/-- **`mW` meets the frozen `RunLayersPre 0`** for `sRl`'s arguments `aRl`. -/
theorem frozenPre_W : ProverAsm.Commit.X64.RunLayers.Frozen.RunLayersPre 0 aRl mW := by
  obtain ⟨-, -, -, h4, h5, -, -, -, -, h10, -, h12, h13, -, -, -, -, -, -, -, -, -, -, h24⟩ := runLayers_pre (rt := ProverAsm.Runtime.Witness.trivialRuntimeAt 0#64 (fun _ ↦ 0#64) fun _ ↦ 0#64)
  have hst : rspOf mW - BitVec.ofNat 64 0 = rspW := by decide
  refine ⟨rfl, by decide, ⟨Nat.zero_le _, by decide, ?_⟩, ?_, h5, ⟨nttEv, nttTb, nttAt_W, ?_, ?_⟩, rfl, rfl,
    ks_ext h10 (by decide), by unfold OffStack NoWrap Apart; decide, h12, h13, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, h24⟩
  · rw [hst]
    exact mapped_of (hold_top (e := (rspW, 8, w 0)) List.mem_cons_self) 8 (by decide)
  · intro t ht
    obtain ⟨⟨hb, hal⟩, hm, hw, -⟩ := h4 t ht
    have hpos : 0 < t.2.length := by
      have : ∀ t ∈ runLayersTables, 0 < t.2.length := by decide
      exact this t ht
    have hlo : 48 ≤ (Kraken.label! t.1).toBitVec.toNat := by
      have : ∀ t ∈ runLayersTables, 48 ≤ (Kraken.label! t.1).toBitVec.toNat := by decide
      exact this t ht
    refine ⟨⟨bytes_ext hb hlo hw, hal⟩, mapped_ext hm hlo hw, hw, ?_⟩
    show Apart _ _ (rspOf mW - BitVec.ofNat 64 0) (0 + 8)
    rw [hst]
    exact low_apart hm hw hpos
  · rw [show reg mW .rdi = nttP from rfl, show aRl.N = 1 from rfl, nttRegions_eq]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_⟩ <;> (unfold OffStack NoWrap Apart; decide)
  · rw [show reg mW .rdi = nttP from rfl, show aRl.N = 1 from rfl, nttRegions_eq]
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_⟩ <;> (unfold Apart; decide)
  · show wordOf dW (off (rspOf mW) (8 * 1)) 8 = 1
    rw [show off (rspOf mW) (8 * 1) = BitVec.ofNat 64 (8 * 0) by decide, arg_word (by decide)]
    rfl
  · show wordOf dW (off (rspOf mW) (8 * 2)) 8 = 0
    rw [show off (rspOf mW) (8 * 2) = BitVec.ofNat 64 (8 * 1) by decide, arg_word (by decide)]
    rfl
  · show wordOf dW (off (rspOf mW) (8 * 3)) 8 = 0
    rw [show off (rspOf mW) (8 * 3) = BitVec.ofNat 64 (8 * 2) by decide, arg_word (by decide)]
    rfl
  · show wordOf dW (off (rspOf mW) (8 * 4)) 8 = 0
    rw [show off (rspOf mW) (8 * 4) = BitVec.ofNat 64 (8 * 3) by decide, arg_word (by decide)]
    rfl
  · show wordOf dW (off (rspOf mW) (8 * 5)) 8 = 0
    rw [show off (rspOf mW) (8 * 5) = BitVec.ofNat 64 (8 * 4) by decide, arg_word (by decide)]
    rfl
  · show Mapped dW (off (rspOf mW) 8) 48
    rw [show off (rspOf mW) 8 = BitVec.ofNat 64 0 by decide]
    intro i hi
    have h := mapped_of (hold_top (mem_arg (j := i / 8) (by omega))) 8 (NativeRustc.length_wordBytes _).ge (i % 8) (Nat.mod_lt _ (by decide))
    rwa [show BitVec.ofNat 64 0 + BitVec.ofNat 64 i = BitVec.ofNat 64 (8 * (i / 8)) + BitVec.ofNat 64 (i % 8) by
      rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]; congr 1; omega]

/-- **`hArgsWrap` is false at `S = 0`**: a state meets the frozen `RunLayersPre 0` and its stack arguments wrap. -/
theorem frozenPre_not_argsWrap : ¬ ∀ (a : RunLayersArgs) (m : MachineData),
    ProverAsm.Commit.X64.RunLayers.Frozen.RunLayersPre 0 a m → NoWrap (rspOf m) (8 + (runLayersArgs m).2) :=
  fun h => by
    have := h aRl mW frozenPre_W
    revert this
    unfold NoWrap runLayersArgs
    decide

end

#guard_axioms frozenPre_not_argsWrap

end ProverAsm.Witness.RunLayersFrozen
