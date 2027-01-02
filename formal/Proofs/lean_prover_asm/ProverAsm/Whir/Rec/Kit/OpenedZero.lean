module

public import ProverAsm.Whir.Rec.Kit.Arg
public import ProverAsm.Whir.Rec.Kit.Cuts
import ProverAsm.Contract.Commit.Layout
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The commitment that level 0 opens, in a later memory

At level 0 the commitment is the caller's: the `ProverData` and the stack's `Vec` are arguments of the call, their buffers held blocks. `opened_zero_keep` is `opened_keep` for that level. `opened_core`: the commitment alone, also from the entry.
-/

namespace ProverAsm.Whir.Rec.Kit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir ProverAsm.Statement.Whir
open ProverAsm.Statement.Whir.X64
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open ProverAsm.Model.Whir.Recursive (LevelState)

public section

section
variable {d d' : DataMem} {p q : BitVec 64} {own mid own' : List (BitVec 64 × Nat)}

/-- Words in a row are data memory. -/
theorem mapped_words {n : Nat} (h : ∀ k < n, ∃ v, UsizeAt d (off p (8 * k)) v) : Mapped d p (8 * n) := fun i hi ↦ by
  obtain ⟨v, hv⟩ := h (i / 8) (by omega)
  have := (ProverAsm.Bus.X64.wordAt_of_usizeAt hv).1 (i % 8) (by omega)
  rwa [off, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at this

/-- The three words of a `Vec`. -/
theorem vec_words {len o : Nat} (h : VecAt d (off p (8 * o)) q len) : ∀ k, o ≤ k → k < o + 3 → ∃ v, UsizeAt d (off p (8 * k)) v := fun k h1 h2 ↦ by
  obtain ⟨cap, h0, h8, h16, -⟩ := h
  have e : ∀ j, off (off p (8 * o)) (8 * j) = off p (8 * (o + j)) := fun j ↦ by rw [off, off, off, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
  have hk : k = o ∨ k = o + 1 ∨ k = o + 2 := by omega
  rcases hk with rfl | rfl | rfl
  · exact ⟨_, h0⟩
  · exact ⟨_, e 1 ▸ h8⟩
  · exact ⟨_, e 2 ▸ h16⟩

/-- **A codeword that keeps nothing**: its header is enough. -/
theorem Eqs.codeword_none {N s w : Nat} {lane : Nat → Array K} {msg : List K} (h : Eqs d d' p 56) (ht : wordOf d p 8 = 2) (hc : CodewordAt d p N s w lane msg) : CodewordAt d' p N s w lane msg := by
  have us : ∀ {o v : Nat}, o + 8 ≤ 56 → UsizeAt d (off p o) v → UsizeAt d' (off p o) v := fun ho hv ↦ (h.sub ho).usize hv
  obtain ⟨h1, h2, h3, deep, maxG, h4, h5, h6, h7, h8⟩ := hc
  refine ⟨us (by omega) h1, us (by omega) h2, us (by omega) h3, deep, maxG, us (by omega) h4, us (by omega) h5, h6, h7, ?_⟩
  rcases h8 with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, n, hn, hl⟩
  · rw [usize_word h0] at ht
    omega
  · rw [usize_word h0] at ht
    omega
  · exact .inr (.inr ⟨(h.mono (by omega)).usize h0, n, us (by omega) hn, hl⟩)

end

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E} {m0 m m' : MachineData}
  {f f' : Nat} {lines lines' : Nat → BitVec 64 × Nat} {own mid own' : List (BitVec 64 × Nat)} {L : List (Nat × Nat)} {N : Nat} {level : Whir.Level} {before : LevelState} {n : Nat}

local notation "taken" => a.owned ++ a.psBufs.blocks

/-- **The commitment that level 0 opens, in a later memory**: the bytes of the call's arguments are the entry's in both (`arg0`, `arg1`), the blocks that stay are the same. -/
theorem opened_core (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (arg0 : ∀ {p : BitVec 64} {n : Nat} {q : BitVec 64}, (p, n) ∈ a.regions.tail → (m0.dmem.get? q).isSome → InRange p n q → m.dmem.get? q = m0.dmem.get? q)
    (arg1 : ∀ {p : BitVec 64} {n : Nat} {q : BitVec 64}, (p, n) ∈ a.regions.tail → (m0.dmem.get? q).isSome → InRange p n q → m'.dmem.get? q = m0.dmem.get? q) (hs : OwnSame mid m.dmem m'.dmem) (hsub : ∀ b ∈ mid, b ∈ own')
    (hpd : ProverDataAt m.dmem a.data a.dataBufs a.μ a.ρ a.stack) (hsv : wordOf m.dmem a.data 8 = 2 → VecKAt m.dmem a.stackVec a.stackBuf a.stack) (hobm : ∀ b ∈ a.openedBlocks m0.dmem, b ∈ mid) :
    OpenedHeld own' a m0 0 level before m' := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hsv0, -, -, -, -, -, -, -, -, hpd0, -⟩ := hE.pre
  -- the bytes of an argument are the same
  have arg : ∀ {p : BitVec 64} {n k : Nat}, (p, n) ∈ a.regions.tail → k ≤ n → Mapped m0.dmem p k → Eqs m.dmem m'.dmem p k := fun {p n k} hr hn hm i hi ↦ by
    have hq : InRange p n (p + BitVec.ofNat 64 i) := inRange_lt' (by omega)
    rw [arg1 hr (hm i hi) hq, arg0 hr (hm i hi) hq]
  have hrd : (a.data, proverDataBytes) ∈ a.regions.tail := by simp [RecArgs.regions]
  have hrs : (a.stackVec, 24) ∈ a.regions.tail := by simp [RecArgs.regions]
  -- the words of the two objects at the entry
  obtain ⟨⟨scap, s0, s8, s16, sle, slt, sne, sal⟩, sks⟩ := hsv0
  have hslen : 0 < a.stack.length := by
    have h1 : a.stack.length = a.nLanes * 2 ^ (a.μ - 6) := hE.pre.2.2.2.2.2.2.2.2.2.2.2.1
    have h2 : 1 ≤ a.nLanes := hE.pre.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [h1]
    exact Nat.mul_pos h2 (Nat.two_pow_pos _)
  have hws : wordOf m0.dmem a.stackVec 8 = scap := usize_word s0
  let rest : List (BitVec 64 × Nat) := [(a.dataBufs.ev, 8 * wordOf m0.dmem (off a.data 72) 8), (a.dataBufs.tb, tableBytes * wordOf m0.dmem (off a.data 96) 8),
      (a.dataBufs.nodes, 32 * wordOf m0.dmem (off a.data 120) 8)] ++
      (if wordOf m0.dmem a.data 8 = 2 then [] else [(BitVec.ofNat 64 (wordOf m0.dmem (off a.data 56) 8), 8 * wordOf m0.dmem (off a.data 48) 8)])
  have htk : a.taken m0.dmem = (a.stackBuf, 8 * scap) :: rest.filter fun b ↦ 0 < b.2 := by
    unfold RecArgs.taken
    rw [hws, List.cons_append, List.filter_cons_of_pos (by simp only [decide_eq_true_eq]; omega)]
  have hnt := hE.takenApart
  rw [htk, List.map_cons] at hnt
  have hns := (List.nodup_cons.mp hnt).1
  -- a buffer of a taken block that is not the stack's
  have buf : ∀ {p : BitVec 64} {c k : Nat}, (p, c) ∈ rest → k ≤ c → Eqs m.dmem m'.dmem p k := fun {p c k} hm hle ↦ by
    by_cases hk0 : k = 0
    · exact fun i hi ↦ by omega
    · have hm' : (p, c) ∈ rest.filter fun b ↦ 0 < b.2 := List.mem_filter.mpr ⟨hm, decide_eq_true (by show 0 < c; omega)⟩
      have hne : p ≠ a.stackBuf := fun e ↦ hns (List.mem_map.mpr ⟨_, hm', e⟩)
      exact Eqs.ofOwn hs (.inr ⟨(p, c), hobm _ (List.mem_filter.mpr ⟨htk ▸ List.mem_cons_of_mem _ hm', decide_eq_true (.inl hne)⟩), rfl, hle⟩)
  obtain ⟨⟨u8, u16, u24, deep, maxG, u32, u40, -, -, hcw0⟩, ⟨⟨hv72, -⟩, hv96, -⟩, ⟨hv120, -, u144, u152⟩, u160⟩ := hpd0
  have e : ∀ o k, off (off a.data o) k = off a.data (o + k) := fun o k ↦ by rw [off, off, off, BitVec.add_assoc, ← BitVec.ofNat_add]
  have cap : ∀ {o : Nat} {p : BitVec 64} {len : Nat}, VecAt m0.dmem (off a.data o) p len → len ≤ wordOf m0.dmem (off a.data o) 8 := fun h ↦ by
    obtain ⟨c, h0, -, -, hl, -⟩ := h
    rw [usize_word h0]
    exact hl
  have hv96 : VecAt m0.dmem (off a.data 96) a.dataBufs.tb (a.μ - 6 + a.ρ) := e 72 24 ▸ hv96
  have tagw : ∃ v, UsizeAt m0.dmem (off a.data (8 * 0)) v := by
    rw [show off a.data (8 * 0) = a.data by simp [off]]
    rcases hcw0 with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ <;> exact ⟨_, h0⟩
  have tail : ∀ k, 9 ≤ k → k < 21 → ∃ v, UsizeAt m0.dmem (off a.data (8 * k)) v := fun k h1 h2 ↦ by
    have h3 : k < 12 ∨ k < 15 ∧ 12 ≤ k ∨ k < 18 ∧ 15 ≤ k ∨ k = 18 ∨ k = 19 ∨ k = 20 := by omega
    rcases h3 with h3 | ⟨h3, h4⟩ | ⟨h3, h4⟩ | rfl | rfl | rfl
    · exact vec_words (o := 9) hv72 k h1 (by omega)
    · exact vec_words (o := 12) hv96 k h4 (by omega)
    · exact vec_words (o := 15) hv120 k h4 (by omega)
    · exact ⟨_, e 120 24 ▸ u144⟩
    · exact ⟨_, e 120 32 ▸ u152⟩
    · exact ⟨_, u160⟩
  have low : ∀ k < 7, ∃ v, UsizeAt m0.dmem (off a.data (8 * k)) v := fun k hk ↦ by
    have h3 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
    rcases h3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tagw
    · exact ⟨_, u8⟩
    · exact ⟨_, u16⟩
    · exact ⟨_, u24⟩
    · exact ⟨_, u32⟩
    · exact ⟨_, u40⟩
    · rcases hcw0 with ⟨-, w, hv⟩ | ⟨-, w, xs, hv, -⟩ | ⟨-, n, hn, -⟩
      · exact vec_words (o := 6) hv.1 6 (by omega) (by omega)
      · exact vec_words (o := 6) hv.1 6 (by omega) (by omega)
      · exact ⟨_, hn⟩
  have hlow : Eqs m.dmem m'.dmem a.data 56 := arg hrd (by decide) (mapped_words (n := 7) low)
  have htag : wordOf m.dmem a.data 8 = wordOf m0.dmem a.data 8 :=
    wordOf_congr fun i hi ↦ arg0 hrd (mapped_words (n := 7) low i (by omega)) (inRange_lt' (by show i < 168; omega))
  have htail : Eqs m.dmem m'.dmem (off a.data 72) 96 := fun i hi ↦ by
    have hm : (m0.dmem.get? (off a.data 72 + BitVec.ofNat 64 i)).isSome :=
      mapped_words (p := off a.data 72) (n := 12) (fun k hk ↦ by rw [e, show 72 + 8 * k = 8 * (9 + k) by omega]; exact tail _ (by omega) (by omega)) i hi
    have hq : InRange a.data proverDataBytes (off a.data 72 + BitVec.ofNat 64 i) := by
      rw [off, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inRange_lt' (by show 72 + i < 168; omega)
    rw [arg1 hrd hm hq, arg0 hrd hm hq]
  obtain ⟨hcw, hntt, htree, h160⟩ := hpd
  unfold OpenedHeld
  rw [ite_eq_left rfl]
  refine ⟨⟨?_, htail.mono (by omega) |>.ntt (buf (by simp [rest]) (Nat.mul_le_mul_left 8 (cap hv72))) (buf (by simp [rest]) (Nat.mul_le_mul_left tableBytes (cap hv96))) hntt, ?_, ?_⟩, fun h2 ↦ ?_,
    fun b hb ↦ hsub b (hobm b hb)⟩
  · by_cases h2 : wordOf m0.dmem a.data 8 = 2
    · exact hlow.codeword_none (htag.trans h2) hcw
    · have hv : ∃ (w : BitVec 64) (len : Nat), VecAt m0.dmem (off a.data 48) w len ∧ wordOf m0.dmem a.data 8 < 2 := by
        rcases hcw0 with ⟨h0, w, hv⟩ | ⟨h0, w, xs, hv, -⟩ | ⟨h0, -⟩
        · exact ⟨w, _, hv.1, by rw [usize_word h0]; decide⟩
        · exact ⟨w, _, hv.1, by rw [usize_word h0]; decide⟩
        · exact absurd (usize_word h0) h2
      obtain ⟨w, len, hv, hlt⟩ := hv
      have hm72 : Mapped m0.dmem a.data 72 := mapped_words (n := 9) fun k hk ↦ by
        by_cases h6 : k < 6
        · exact low k (by omega)
        · exact vec_words (o := 6) hv k (by omega) (by omega)
      have h72 : Eqs m.dmem m'.dmem a.data 72 := arg hrd (by decide) hm72
      have hb0 : CodewordBuf m.dmem a.data = CodewordBuf m0.dmem a.data :=
        Eqs.codewordBuf fun i hi ↦ arg0 hrd (hm72 i hi) (inRange_lt' (by show i < 168; omega))
      refine h72.codeword (htag ▸ hlt) (fun x hx ↦ ?_) hcw
      rw [hb0] at hx
      unfold CodewordBuf at hx
      rw [ite_eq_right h2, Option.mem_some_iff] at hx
      subst hx
      obtain ⟨c, h0, h8, h16, hl, -⟩ := hv
      rw [e] at h16
      refine buf (c := 8 * wordOf m0.dmem (off a.data 48) 8) (by simp [rest, h2]) ?_
      rw [usize_word h0, usize_word h16]
      omega
  · exact (show Eqs m.dmem m'.dmem (off a.data 120) 40 from e 72 48 ▸ htail.sub (by omega)).tree (buf (by simp [rest]) (Nat.mul_le_mul_left 32 (cap hv120))) htree
  · exact (show Eqs m.dmem m'.dmem (off a.data 160) 8 from e 72 88 ▸ htail.sub (by omega)).usize h160
  · have h2' : wordOf m0.dmem a.data 8 = 2 := by rw [← htag, ← (hlow.mono (k := 8) (by omega)).word]; exact h2
    have hm24 : Mapped m0.dmem a.stackVec 24 := mapped_words (n := 3) fun k hk ↦ vec_words (o := 0) (q := a.stackBuf) (len := a.stack.length)
      ⟨scap, by simpa [off] using s0, by simpa [off] using s8, by simpa [off] using s16, sle, slt, sne, sal⟩ k (by omega) (by omega)
    have hv := hsv (htag.trans h2')
    refine ⟨(arg hrs (Nat.le_refl 24) hm24).vec hv.1, Eqs.ks (Eqs.ofOwn hs (.inr ⟨(a.stackBuf, 8 * scap), hobm _ (List.mem_filter.mpr ⟨?_, decide_eq_true (.inr h2')⟩), rfl, by show 8 * _ ≤ 8 * _; omega⟩)) hv.2⟩
    rw [htk]
    exact List.mem_cons_self

/-- **The commitment that level 0 opens**: the blocks that the stack and the `ProverData` hold are at different addresses. -/
theorem opened_zero_keep (hE : RecEntry rt S σ T pool wp tb cell sc a W m0)
    (hk : CallKept rt S σ T pool wp tb cell sc f taken a.ps m0 σ' lines own m) (hk' : CallKept rt S σ T pool wp tb cell sc f' taken a.ps m0 σ'' lines' own' m')
    (hf : FrSame m0 recFrame N L m.dmem m'.dmem) (hs : OwnSame mid m.dmem m'.dmem) (hsub : ∀ b ∈ mid, b ∈ own') (h : RecOpened a m0 own 0 level before n m)
    (hc : (clear L 72 && clear L 448 && clear L 664 && clear L 560) = true) (ho : 1856 ≤ N) (hst : Stays own mid ((a.openedBlocks m0.dmem).map (·.1))) :
    RecOpened a m0 own' 0 level before n m' := by
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
  have hh := h.held
  unfold OpenedHeld at hh
  rw [ite_eq_left rfl] at hh
  obtain ⟨hpd, hsv, hob⟩ := hh
  have hobm : ∀ b ∈ a.openedBlocks m0.dmem, b ∈ mid := fun b hb ↦ hst b (hob b hb) (List.mem_map_of_mem hb)
  refine ⟨opened_core hE (fun hr hm hq ↦ arg_keep hE hk hr hm hq) (fun hr hm hq ↦ arg_keep hE hk' hr hm hq) hs hsub hpd hsv hobm, hf.frWord h.tag c1 (by omega), ?_, fun h0 ↦ absurd rfl h0⟩
  · have hm := h.msg
    by_cases h2 : wordOf m0.dmem a.data 8 = 2
    · rw [ite_eq_left ⟨rfl, h2⟩] at hm ⊢
      exact ⟨hf.frWord hm.1 c2 (by omega), hf.frWord hm.2.1 c3 (by omega), hf.frWord hm.2.2 c4 (by omega)⟩
    · rw [ite_eq_right fun hx ↦ h2 hx.2] at hm ⊢
      exact ⟨hf.frWord hm.1 c2 (by omega), hf.frWord hm.2.1 c3 (by omega), hf.frWord hm.2.2 c4 (by omega)⟩

end

end

end ProverAsm.Whir.Rec.Kit
