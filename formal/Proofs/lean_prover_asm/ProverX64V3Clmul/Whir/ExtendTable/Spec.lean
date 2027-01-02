module

public import ProverX64V3Clmul.Whir.ExtendTable.Run
public import ProverX64V3Clmul.Whir.Open.HeapWalk.Enter
public import ProverX64V3Clmul.Whir.Open.HeapWalk.Give
public import ProverX64V3Clmul.Hints.ReservePcs
import ProverAsm.Heavy

/-!
# `stack_open::basis::extend_table` meets its contract

- `flatE`, `hasE_of`, `hasE_bytes`: a list of elements as bytes. `ok_of`, `hd_of`, `enter`: what the precondition gives. `post`: what a run returns with is the contract's.
- `extend_spec`: a run returns with the table appended, or the allocation of the one reservation was refused. The `grow_one` and the three bounds checks are not reached.
-/

namespace ProverX64V3Clmul.Whir.ExtendTable

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.Whir.Open ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverAsm.Runtime hiding setAt byteOf
open ProverX64V3Clmul.Whir.BasisExtendTable (code entryLabel)
open ProverX64V3Clmul.Ntt.Transpose (pcsReserveSym)
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverX64V3Clmul.Whir.ChunkWalk (limb)
open ProverAsm.Statement (TablesAt tableRegions)
open ProverAsm.Statement.Commit (off)
open ProverAsm.Statement.Commit.X64 (InRegions Regions OffStack)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open ProverAsm.Model.Whir.StackOpen (extendTable extendTable_getD)
open ProverAsm.Field.Lanes (tab0 tab1)
open LeanVM.Parameters

set_option Elab.async false

public section

/-! ## Elements as bytes -/

theorem flatE (xs : List E) {i u : Nat} (hi : i < xs.length) (hu : u < 24) : (xs.flatMap E.toBytes).getD (24 * i + u) 0 = NativeRustcX64.Sym.byteOf (limb (xs.getD i 0) (u / 8)) (u % 8) := by
  have e : xs.flatMap E.toBytes = (List.range xs.length).flatMap fun j ↦ (xs.getD j 0).toBytes := by
    have : xs = (List.range xs.length).map fun j ↦ xs.getD j 0 := List.ext_getElem (by simp) fun j h1 h2 ↦ by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
    conv_lhs => rw [this, List.flatMap_map]
  rw [e, ChunkWalk.flat_get _ 24 (fun _ ↦ ChunkWalk.length_eBytes _) _ i hi u hu, ChunkWalk.byte_toBytes _ hu]

theorem hasE_of {d : DataMem} {p : BitVec 64} {xs : List E} (h : BytesAt d p (xs.flatMap E.toBytes)) : HasE xs.length (xs.getD · 0) p d := fun i hi u hu ↦ by
  have hl : 24 * i + u < (xs.flatMap E.toBytes).length := by rw [ProverX64V3Clmul.Whir.Chunks.es_length]; omega
  rw [h _ hl, ← flatE xs hi hu, List.getD_eq_getElem _ _ hl]

theorem hasE_bytes {d : DataMem} {p : BitVec 64} {xs : List E} (h : HasE xs.length (xs.getD · 0) p d) : BytesAt d p (xs.flatMap E.toBytes) := fun j hj ↦ by
  have hl := hj
  rw [ProverX64V3Clmul.Whir.Chunks.es_length] at hl
  have := h (j / 24) (by omega) (j % 24) (Nat.mod_lt _ (by decide))
  rw [← flatE xs (by omega) (Nat.mod_lt _ (by decide)), Nat.div_add_mod, List.getD_eq_getElem _ _ hj] at this
  exact this

/-! ## The entry -/

/-- The call at `m`. -/
@[expose] def fx [Kraken.Labels] (rt : Runtime) (σ : RtState) (m : MachineData) (S : Nat) (a : Args) : Fx where
  rt := rt
  σ0 := σ
  m0 := m
  S := S
  F := 128
  Rd := InRegions (tableRegions tables ++ [(a.f, 32 * a.fs.length)])
  Wr := InRegions [(a.v, 24)]
  gv := a.h.block 24

@[expose] def cx [Kraken.Labels] (a : Args) : Cx :=
  ⟨a.v, a.f, (Kraken.Labels.label! ".LCPI656_0").toBitVec, (Kraken.Labels.label! ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.51").toBitVec, a.out, a.fs⟩

theorem shuffle_bytes : ∀ i < 8, Chunks.shuffle.getD i 0 = NativeRustcX64.Sym.byteOf (BitVec.ofNat 64 tab0) i ∧ Chunks.shuffle.getD (8 + i) 0 = NativeRustcX64.Sym.byteOf (BitVec.ofNat 64 tab1) i := by
  decide +kernel

section
variable [Host] {rt : Runtime} {k S Sr : Nat} {σ : RtState} {a : Args} {m : MachineData}

omit [Host] in
theorem tabs [Kraken.Labels] : tableRegions tables = [((Kraken.Labels.label! ".LCPI656_0").toBitVec, 16), ((Kraken.Labels.label! ".Lanon.94652743c5a109e45c8ff487e7f2c5e1.51").toBitVec, 24)] := by
  unfold tableRegions tables
  rw [List.map_cons, List.map_cons, List.map_nil, show (Chunks.shuffle.length) = 16 from rfl]
  simp only
  rw [ChunkWalk.length_eBytes]

/-- A region's bytes. -/
theorem reg_off (hpre : ExtendPre rt S σ a m) {r : BitVec 64 × Nat} (h : OffStack m S r.1 r.2 ∧ (∀ i < r.2, ¬ σ.own (off r.1 i)) ∧ GotApart r.1 r.2) (hm : Mapped m.dmem r.1 r.2) {q : BitVec 64}
    (hq : InRange r.1 r.2 q) : (m.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ scratchRet m S q ∧ ∀ l ∈ runtimeSyms, ∀ i < 8, q ≠ gotAddr l + BitVec.ofNat 64 i :=
  region_off (rs := [r]) hpre.rt.1 ⟨fun r' hr ↦ by rw [List.mem_singleton.mp hr]; exact h, List.pairwise_singleton _ _⟩ (fun r' hr ↦ by rw [List.mem_singleton.mp hr]; exact hm) ⟨r, List.mem_singleton_self _, hq⟩

theorem tab_map (hpre : ExtendPre rt S σ a m) : ∀ t ∈ tableRegions tables, Mapped m.dmem t.1 t.2 := fun t ht ↦ by
  obtain ⟨t', h', rfl⟩ := List.mem_map.mp ht
  exact (hpre.tables t' h').2.1

/-- **The `Vec`** is mapped. -/
theorem vec_map (hpre : ExtendPre rt S σ a m) : Mapped m.dmem a.v 24 := fun i hi ↦ by
  obtain ⟨h0, h1, h2, -⟩ := hpre.vec
  rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ 16 ≤ i) with h | h | h
  · exact h0.1 i h
  · have := h1.1 (i - 8) (by omega)
    rwa [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, shift_add, show 8 + (i - 8) = i by omega] at this
  · have := h2.1 (i - 16) (by omega)
    rwa [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, shift_add, show 16 + (i - 16) = i by omega] at this

/-- **What the precondition gives.** -/
theorem ok_of (hpre : ExtendPre rt S σ a m) (hS : 128 ≤ S) : Ok' (fx rt σ m S a) (cx a) := by
  obtain ⟨⟨hrg, hpw⟩, hT, hTR⟩ := hpre.apart
  have hrt := hpre.rt
  have hv := hrg (a.v, 24) List.mem_cons_self
  have hf := hrg (a.f, 32 * a.fs.length) (List.mem_cons_of_mem _ List.mem_cons_self)
  have hp1 := List.pairwise_cons.mp hpw
  have hp2 := List.pairwise_cons.mp hp1.2
  have hbk : ∀ c ∈ a.h.block 24, c ∈ a.regions := fun c hc ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc)
  have hro : ∀ r ∈ tableRegions tables ++ [(a.f, 32 * a.fs.length)], (OffStack m S r.1 r.2 ∧ (∀ i < r.2, ¬ σ.own (off r.1 i)) ∧ GotApart r.1 r.2) ∧ Mapped m.dmem r.1 r.2 ∧
      Apart r.1 r.2 a.v 24 ∧ ∀ c ∈ a.h.block 24, Apart r.1 r.2 c.1 c.2 := fun r hr ↦ by
    rcases List.mem_append.mp hr with hr | hr
    · exact ⟨hT r hr, tab_map hpre r hr, hTR r hr _ List.mem_cons_self, fun c hc ↦ hTR r hr c (hbk c hc)⟩
    · obtain rfl := List.mem_singleton.mp hr
      refine ⟨hf, hpre.facMap, ?_, fun c hc ↦ hp2.1 c hc⟩
      have := hp1.1 _ List.mem_cons_self
      unfold Apart at this ⊢; simp only at this ⊢; omega
  have hnb : ∀ {r : BitVec 64 × Nat} {q : BitVec 64}, NoWrap r.1 r.2 → (∀ c ∈ a.h.block 24, Apart r.1 r.2 c.1 c.2) → InRange r.1 r.2 q → (m.dmem.get? q).isSome → ¬ σ.own q → ¬ HeapBase σ m (a.h.block 24) q :=
    fun hw hc hq h1 h2 h ↦ by
      rcases h with h | h | ⟨c, hm, h⟩
      · exact h2 h
      · exact not_none_of_some h1 h
      · exact apart_not (hc c hm) hw (hrg c (hbk c hm)).1.1 hq h
  have hvo := fun {q : BitVec 64} (hq : InRange a.v 24 q) ↦ reg_off hpre hv (vec_map hpre) hq
  have hvb := fun {q : BitVec 64} (hq : InRange a.v 24 q) ↦ hnb (r := (a.v, 24)) hv.1.1 (fun c hc ↦ hp1.1 c (List.mem_cons_of_mem _ hc)) hq (hvo hq).1 (hvo hq).2.1
  have hsw : NoWrap (rspOf m - BitVec.ofNat 64 S) (S + 8) := by
    have := hrt.1.1; have := hrt.1.2.1
    unfold NoWrap; rw [ChunkWalk.toNat_sub hrt.1.1]; omega
  have hsb : ∀ q, scratchRet m S q → ¬ HeapBase σ m (a.h.block 24) q := fun q hq h ↦ by
    rcases h with h | h | ⟨c, hm, h⟩
    · exact hrt.2.2.2.1 q hq h
    · obtain ⟨i, hi, rfl⟩ := exists_off (b := (rspOf m - BitVec.ofNat 64 S, S + 8)) hq
      exact not_none_of_some (hrt.1.2.2 i hi) h
    · exact apart_not (hrg c (hbk c hm)).1.2 (hrg c (hbk c hm)).1.1 hsw h hq
  have hrd : ∀ r ∈ tableRegions tables ++ [(a.f, 32 * a.fs.length)], ∀ n, 0 < n → n ≤ r.2 → In (fx rt σ m S a).Rd r.1 n := fun r hr n h0 hn ↦ by
    refine ⟨?_, h0, fun i hi ↦ ⟨r, hr, inRange_lt (by omega)⟩⟩
    have := (hro r hr).1.1.1
    unfold NoWrap at this ⊢; omega
  refine { ok := ?_, F := rfl, rt1 := ?_, rt2 := ?_, rv := ⟨hv.1.1, by decide, fun i hi ↦ ⟨_, List.mem_singleton_self _, inRange_lt hi⟩⟩, rf := fun h0 ↦ ?_, facs := hpre.factors, n64 := hpre.len, few := hpre.few
           al := hpre.align }
  · refine ⟨hrt.1, hS, hpre.rule.1, (by show 128 % 16 = 0; rfl), fun q hq ↦ ?_, fun q ⟨r, hr, hq⟩ ↦ ?_, fun q ⟨r, hr, hq⟩ ↦ ?_⟩
    · rcases hq with hq | ⟨r, hr, hq⟩
      · exact ⟨hsb q hq, fun l hl i hi e ↦ hrt.2.2.2.2.2 l hl i hi (e ▸ hq)⟩
      · obtain rfl := List.mem_singleton.mp hr
        exact ⟨hvb hq, (hvo hq).2.2.2⟩
    · obtain rfl := List.mem_singleton.mp hr
      exact (hvo hq).2.2.1
    · obtain ⟨h1, h2, h3, h4⟩ := hro r hr
      obtain ⟨o1, o2, o3, -⟩ := reg_off hpre h1 h2 hq
      refine ⟨hnb h1.1.1 h4 hq o1 o2, fun hs ↦ hs.elim o3 fun ⟨r', hr', hq'⟩ ↦ ?_⟩
      obtain rfl := List.mem_singleton.mp hr'
      exact apart_not h3 h1.1.1 hv.1.1 hq hq'
  · exact hrd (_, 16) (List.mem_append_left _ (by rw [tabs]; exact List.mem_cons_self)) 16 (by decide) (Nat.le_refl _)
  · exact hrd (_, 24) (List.mem_append_left _ (by rw [tabs]; exact List.mem_cons_of_mem _ (List.mem_singleton_self _))) 16 (by decide) (by show 16 ≤ 24; omega)
  · exact hrd (a.f, 32 * a.fs.length) (List.mem_append_right _ (List.mem_singleton_self _)) _ (by show 0 < 32 * a.fs.length; have : 0 < a.fs.length := h0; omega) (Nat.le_refl _)

theorem hd_of (hpre : ExtendPre rt S σ a m) : Hd (fx rt σ m S a) (cx a) a.h :=
  ⟨rfl, hpre.vec.1, hpre.vec.2.1, hpre.vec.2.2.2, hpre.al8, hasE_of hpre.vals⟩

theorem enter (hpre : ExtendPre rt S σ a m) (hS : 128 ≤ S) :
    ∃ g, HAt (fx rt σ m S a) k c0 (a.h.block 24) (F0 (fx rt σ m S a) (cx a) a.h) g ⟨m, Host.addrOf k⟩ := by
  have hv := ok_of hpre hS
  have hrt := hpre.rt
  have hp0 : Hp (fx rt σ m S a) (a.h.block 24) m := Hp.start (x := fx rt σ m S a) ⟨hrt.2.1, hrt.2.2.1, hrt.2.2.2.2.1⟩ hpre.live hpre.rule.2
  have hlen : a.out.length < 2 ^ 64 := by have := hpre.few; have := Nat.two_pow_pos a.fs.length; omega
  refine ⟨g0 (fx rt σ m S a) fun j ↦ if j = 18 then (cx a).t1 else if j = 34 then (cx a).t2 else if j = 20 then a.h.cap else if j = 21 then a.h.ptr else BitVec.ofNat 64 a.out.length, ?_⟩
  have T := fun (t : Label × List UInt8) (ht : t ∈ tables) ↦ (hpre.tables t ht).1.1
  have T1 := T (".LCPI656_0", Chunks.shuffle) List.mem_cons_self
  have T2 := T (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.51", E.toBytes 1) (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  have b1 : ∀ i < 16, m.dmem.get? ((cx a).t1 + BitVec.ofNat 64 i) = some (Chunks.shuffle.getD i 0) := fun i hi ↦ by
    have h : i < Chunks.shuffle.length := hi
    rw [List.getD_eq_getElem _ _ h]; exact T1 i h
  have b2 : ∀ i < 24, m.dmem.get? ((cx a).t2 + BitVec.ofNat 64 i) = some (NativeRustcX64.Sym.byteOf (limb 1 (i / 8)) (i % 8)) := fun i hi ↦ by
    have h : i < (E.toBytes 1).length := by rw [ChunkWalk.length_eBytes]; exact hi
    rw [← ChunkWalk.byte_toBytes _ hi, List.getD_eq_getElem _ _ h]; exact T2 i h
  have hR : HeapWalk.Regs (fx rt σ m S a) c0 (a.h.block 24) (g0 (fx rt σ m S a) fun j ↦ if j = 18 then (cx a).t1 else if j = 34 then (cx a).t2 else if j = 20 then a.h.cap else if j = 21 then a.h.ptr else BitVec.ofNat 64 a.out.length) :=
    (L0.cut_shape _ _ _ _ _ _ _ _ _).good rfl (by decide) hv.ok hp0 ⟨hv.rt1, hv.rt2, trivial⟩ trivial ⟨.inl (by show In _ (reg m .rdi) 24; rw [hpre.rdi]; exact hv.rv), trivial⟩ (List.pairwise_singleton _ _) ⟨trivial, trivial⟩
  refine .enter hv.ok hp0 hR rfl rfl rfl (fun w hw ↦ ?_) (fun p hp ↦ ?_) (aliasOk ⟨al0 rfl rfl, trivial⟩)
    { g3 := hpre.rdx, g4 := hpre.rsi, g5 := hpre.rdi, g18 := rfl, g34 := rfl, g20 := rfl, g21 := rfl, g22 := rfl, m0 := rfl }
  · have hw : w = ⟨3, 16, 8, .var 22⟩ ∨ w = ⟨3, 0, 8, .var 20⟩ ∨ w = ⟨3, 8, 8, .var 21⟩ ∨ w = ⟨0, 128, 8, .var 16⟩ ∨ w = ⟨1, 0, 8, .lit tab0⟩ ∨ w = ⟨1, 8, 8, .lit tab1⟩ ∨ w = ⟨2, 0, 8, .lit 1⟩ ∨ w = ⟨2, 8, 8, .lit 0⟩ := by
      simp only [c0, Lay.cut, L0, vW, tabW, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw
      tauto
    obtain ⟨v0, v1, v2, -⟩ := hpre.vec
    have hdi : reg m .rdi = a.v := hpre.rdi
    have hb := fun (o n : Nat) (y : BitVec 64) (h : WordAt m.dmem (a.v + BitVec.ofNat 64 o) 8 n) (e : y.toNat = n) (i : Nat) (hi : i < 8) ↦
      (show m.dmem.get? (reg m .rdi + BitVec.ofNat 64 (o + i)) = some (NativeRustcX64.Sym.byteOf y i) by rw [hdi, ← shift_add]; exact ChunkWalk.byte_of_word h e hi)
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inr (hb 16 _ _ v2 (by show (BitVec.ofNat 64 a.out.length).toNat = _; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen]))
    · exact .inr (hb 0 _ _ (by rw [BitVec.add_zero]; exact v0) rfl)
    · exact .inr (hb 8 _ _ v1 rfl)
    · exact .inl rfl
    · exact .inr fun i hi ↦ (b1 (0 + i) (by simp only at hi; omega)).trans (by rw [Nat.zero_add]; exact congrArg some (shuffle_bytes i hi).1)
    · exact .inr fun i hi ↦ (b1 (8 + i) (by simp only at hi; omega)).trans (congrArg some (shuffle_bytes i hi).2)
    · refine .inr fun i hi ↦ (b2 (0 + i) (by simp only at hi; omega)).trans ?_
      simp only at hi
      rw [show (0 + i) / 8 = 0 by omega, show (0 + i) % 8 = i by omega, limb_one]; rfl
    · refine .inr fun i hi ↦ (b2 (8 + i) (by simp only at hi; omega)).trans ?_
      simp only at hi
      rw [show (8 + i) / 8 = 1 by omega, show (8 + i) % 8 = i by omega, limb_one]; rfl
  · have hp : p = (".LCPI656_0", 1) ∨ p = (".Lanon.94652743c5a109e45c8ff487e7f2c5e1.51", 2) := by simpa [c0, Lay.cut, L0] using hp
    rcases hp with rfl | rfl <;> exact Env.base_eq rfl

/-! ## The return -/

omit [Host] in
/-- The list that the contract names. -/
theorem list_eq (a : Args) : (extendTable a.out.toArray a.fs).toList.length = a.out.length + 2 ^ a.fs.length ∧
    ∀ p < a.out.length + 2 ^ a.fs.length, (extendTable a.out.toArray a.fs).toList.getD p 0 = Cx.C ⟨a.v, a.f, 0, 0, a.out, a.fs⟩ a.fs.length p := by
  obtain ⟨h1, h2, h3⟩ := extendTable_getD a.out.toArray a.fs
  have hs : a.out.toArray.size = a.out.length := rfl
  rw [hs] at h1 h2 h3
  have e : ∀ (A : Array E) p, A.toList.getD p 0 = A.getD p 0 := fun A p ↦ by
    rw [List.getD_eq_getElem?_getD, Array.getElem?_toList, Array.getD_eq_getD_getElem?]
  refine ⟨by rw [Array.length_toList, h1], fun p hp ↦ ?_⟩
  rw [e]
  unfold Cx.C Cx.T Cx.s
  simp only
  by_cases h : p < a.out.length
  · rw [ite_eq_left h, h2 p h, ← e]
  · have := h3 (p - a.out.length) (by omega)
    rw [show a.out.length + (p - a.out.length) = p by omega] at this
    rw [ite_eq_right h, this, List.take_length]

/-- **What a run returns with is the contract's.** -/
theorem post (hpre : ExtendPre rt S σ a m) (hS : 128 ≤ S) {w : BitVec 64 × Nat} {st : MachineState} (h : Out (fx rt σ m S a) (cx a) w st) : ExtendPost rt S σ a m st.data := by
  have hv := ok_of hpre hS
  obtain ⟨-, -, hsv, hp, hso, ⟨w0, w1, w2⟩, ⟨hroom, hal⟩, has⟩ := h
  obtain ⟨hl, hg⟩ := list_eq a
  have hsz := hp.size (blk_mem w)
  have hnw := hp.noWrap (blk_mem w)
  simp only at hsz hnw
  have hroom : a.out.length + 2 ^ a.fs.length ≤ w.2 := hroom
  have h2 := Nat.two_pow_pos a.fs.length
  have hW : (fx rt σ m S a).Wr = InRange a.v 24 := by
    funext q
    exact propext ⟨fun ⟨r, hr, h⟩ ↦ by rwa [List.mem_singleton.mp hr] at h, fun h ↦ ⟨_, List.mem_singleton_self _, h⟩⟩
  obtain ⟨σ', hpost, hown, hsl, hbs, -, hdf⟩ := hp.swapped hsv hso
  have hcap : (BitVec.ofNat 64 w.2).toNat = w.2 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hbk : VecHdr.block ⟨BitVec.ofNat 64 w.2, w.1⟩ 24 = [(w.1, 24 * w.2)] := by
    rw [hd_blk (fun e ↦ by have := congrArg BitVec.toNat e; rw [hcap] at this; have : w.2 = 0 := this; omega)]
    unfold blk; rw [hcap]
  refine ⟨σ', ⟨BitVec.ofNat 64 w.2, w.1⟩, by rw [← hW]; exact hpost, fun p hp' ho ↦ ?_, ⟨by rw [hcap]; exact w0, w1, by rw [hl]; exact w2, by rw [hl, hcap]; exact hroom⟩, hsz.2.2.1, hal, ?_, ?_, ?_, ?_, hdf⟩
  · exact (hv.ok.st p (.inr (by rw [hW]; exact hp'))).1 (hown p ho)
  · rw [hl]; unfold NoWrap at hnw ⊢; simp only; omega
  · refine hasE_bytes ?_
    rw [hl]
    exact has.congr hg
  · rw [hbk]; exact hsl
  · rw [hbk]
    refine .inr fun b hb ↦ ?_
    obtain rfl := List.mem_singleton.mp hb
    refine ⟨fun i hi ↦ (hp.byte (blk_mem w) (inRange_lt hi)).1, hnw, fun i hi ↦ ⟨?_, ?_, fun hs ↦ ?_⟩⟩
    · exact hbs _ (inRange_lt hi)
    · exact hpost.2.2.1.1 _ ((hsl _).mpr (.inr (List.mem_singleton_self _))) i hi
    · exact (hv.ok.base_off (hp.byte (blk_mem w) (inRange_lt hi)).2).1 (.inl hs)

/-! ## The contract -/

/-- A growing callee is in the stage. -/
theorem sub_mem {F : List Directive} {ls : List Label} {l : Label} (h : l ∈ ls) : growSub l ∈ (allocEnds F k ls).subs := List.mem_map_of_mem h

omit [Host] in
/-- The reservation's label is its code's. -/
theorem res_label : pcsReserveSym = ProverX64V3Clmul.Std.AllocGlobal2.entryLabel := by decide +kernel

/-- **`extend_table` meets its contract**, given `do_reserve_and_handle`'s. -/
theorem extend_named (hp : Placed code k) (hres : Runtime.ReserveStopFor AllocAbort pcsReserveSym 24 8 rt Sr) (hS : Sr + 128 ≤ S) : ExtendSpec k rt S := by
  intro σ a m hpre
  rw [show Kraken.label! entryLabel = Host.addrOf k from hp.label (j := 0) rfl]
  obtain ⟨g, h0⟩ := enter (k := k) hpre (by omega)
  refine (run_all hp (ok_of hpre (by omega)) (hd_of hpre) hres hS h0).mono fun st h ↦ ?_
  rcases h with ⟨w, h⟩ | ⟨c, r1, r2, r3, r4⟩
  · exact .inl ⟨h.1, h.2.1, post hpre (by omega) h⟩
  · rw [res_label] at r2
    have hm : ProverX64V3Clmul.Std.AllocGlobal2.entryLabel ∈ [ProverX64V3Clmul.Std.AllocGlobal2.entryLabel, ProverX64V3Clmul.Field.Gf264x3F192GrowOne3.entryLabel] := List.mem_cons_self
    exact .inr (.sub (sub_mem hm) r1 r2 ⟨r3, r4⟩)

/-- **`extend_table` meets its contract**, its callees from their placed code and the C library's contracts. -/
theorem extend_spec {kr kf S0 : Nat} (hp : Placed code k) (hr : Placed ProverX64V3Clmul.Std.AllocGlobal2.code kr) (hf : Placed ProverX64V3Clmul.Std.RawVecInnerFinishGrow.code kf)
    (hL : ProverX64V3Clmul.Execute.LibSpecs rt S0) (hS : S0 + 256 ≤ S) : ExtendSpec k rt S :=
  extend_named (Sr := S0 + 128) hp (ProverX64V3Clmul.Hints.reserve_pcs_few hr hf hL (Nat.le_refl _) (by decide) (by decide) (by decide) (by decide)) (by omega)

end

end

#guard_axioms extend_spec

end ProverX64V3Clmul.Whir.ExtendTable
