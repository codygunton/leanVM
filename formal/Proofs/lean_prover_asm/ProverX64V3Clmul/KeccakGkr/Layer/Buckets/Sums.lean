module

public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.SumWalks
public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.RowStage
public import ProverX64V3Clmul.KeccakGkr.Value.Body
import ProverAsm.Heavy

/-!
# The transposes' loop on the machine (x86-64)

From the rows' end (directive `1327`) to the next task (`1863`): per payload word, the three columns of `64` words that `transpose64` gives, then `64` products into the sums.

- `SumsAt`, `ColAt`: the sums and the columns in memory. `Src`: the words at `1280` are bits of the gathered rows.
- `gat_step`, `sw_step`, `fix_step`, `col_step`: a column. `prd_step`, `prd_loop`: the products. `wrd_step`: a payload word.
- `sums_stage`: the sums then are `sumsLoop`'s.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Buckets

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.KeccakGkr.ProverPartClosure1
open ProverAsm.Runtime hiding Conf Placed
open ProverAsm.Runtime.X64 (Conf)
open ProverX64V3Clmul.KeccakGkr.Skip (wordAt)
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd
open ProverX64V3Clmul.KeccakGkr.Prove (qOf uxor qOf_uxor)
open ProverX64V3Clmul.KeccakGkr.Value (qOf_mul lo hi)
open ProverAsm.Model.KeccakGkr.Callees
open ProverAsm.Model.KeccakGkr.Witness (transpose64 bit_transpose64)
open ProverAsm.FieldE (F192 F192Unreduced mulUnreduced)
open LeanVM.Parameters (E)
open ProverAsm.Witness.X64 (bitIs getLsbD_of_bitIs)
open ProverAsm.Witness.X64.Transpose (permW permW_lt)

@[expose] public section

/-- **The sums in memory**, six words each. -/
def SumsAt (L : Lay) (s : ℕ → F192Unreduced) (d : DataMem) : Prop := ∀ n < 1536, ∀ j < 6, L.w d 3 (48 * n + 8 * j) = qOf (s n) j

/-- Column `k` of payload word `m`. -/
def colW (R : ℕ → Part) (m k t : ℕ) : BitVec 64 := (transpose64 (fun b ↦ UInt64.ofNat (R (64 * k + b) m)) t).toBitVec

/-- **The first `n` columns** of payload word `m`, from `RSP + 7648`. -/
def ColAt (L : Lay) (R : ℕ → Part) (m n : Nat) (d : DataMem) : Prop := ∀ k < n, ∀ t < 64, L.w d 0 (7648 + 512 * k + 8 * t) = colW R m k t

/-- Bit `c` of word `z` from `RSP + 1280` is the bit of `W` that the maps `l` say. -/
def Src (L : Lay) (l : List (List Nat)) (W : Nat → BitVec 64) (d : DataMem) : Prop :=
  ∀ z < 64, ∀ c < 64, (L.w d 0 (1280 + 8 * z)).getLsbD c = (W (thru l z c).1).getLsbD (thru l z c).2

/-- **The weights that the code follows**: the closure's words, the weights' vector, the task's weight `w`. -/
structure Ptr2 [Host] (L : Lay) (S' : Nat) (C : Conf) (d0 : DataMem) (fo wv wts : BitVec 64) (nW task : Nat) (w : F192) : Prop where
  rFo : Rg L S' C d0 fo 24
  rWv : Rg L S' C d0 wv 24
  rWt : Rg L S' C d0 (wts + BitVec.ofNat 64 (24 * task)) 24
  wvP : wordAt d0 (fo + BitVec.ofNat 64 16) = wv
  wtP : wordAt d0 (wv + BitVec.ofNat 64 8) = wts
  wtL : wordAt d0 (wv + BitVec.ofNat 64 16) = BitVec.ofNat 64 nW
  lt : task < nW
  nW64 : nW < 2 ^ 64
  wt : ∀ i < 3, wordAt d0 (wts + BitVec.ofNat 64 (24 * task) + BitVec.ofNat 64 (8 * i)) = [w.c0, w.c1, w.c2].getD i 0

/-- The registers of the payload words' loop. -/
structure WrdR (L : Lay) (rb wv stp fo : BitVec 64) (task : Nat) (m : MachineData) : Prop where
  rbp : reg m .rbp = rb
  rbx : reg m .rbx = BitVec.ofNat 64 task
  rcx : reg m .rcx = wv
  r13 : reg m .r13 = fo
  r12 : reg m .r12 = stp
  r14 : reg m .r14 = L.F + BitVec.ofNat 64 8672
  r15 : reg m .r15 = L.F + BitVec.ofNat 64 1536

/-- The frame's words of the loop, at payload word `m`. -/
def sumW (L : Lay) (m : Nat) : List (Nat × BitVec 64) := [(0, L.sums + BitVec.ofNat 64 (3072 * m + 32)), (24, 1536#64), (672, L.rows)]

/-- What a column writes, and the columns. -/
def flCol : List (Nat × Nat) := [(32, 64), (448, 512), (1280, 1792), (7648, 9184)]

/-- What the loop writes. -/
def limSums : List (Nat × Nat × Nat) := frl ((0, 8) :: flCol) ++ [(3, 0, sumsBytes)]

end

public section

theorem limSums_ok : LimOk limSums := by
  intro p hp
  simp only [limSums, flCol, frl, List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with (rfl | rfl | rfl | rfl | rfl) | rfl <;> exact ⟨by decide, by decide⟩

theorem flCol_ok : LimOk (frl flCol) := by
  intro p hp
  simp only [flCol, frl, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

theorem WrdR.keep {L : Lay} {rb wv stp fo : BitVec 64} {task : Nat} {m m' : MachineData} (h : WrdR L rb wv stp fo task m) {l : List Reg64} (hk : Kr l m m')
    (hl : ([Reg64.rbp, .rbx, .rcx, .r13, .r12, .r14, .r15].all fun g ↦ !l.contains g) = true) : WrdR L rb wv stp fo task m' := by
  have e : ∀ g ∈ [Reg64.rbp, .rbx, .rcx, .r13, .r12, .r14, .r15], reg m' g = reg m g := fun g hg ↦ hk g (by rintro rfl; simp at hg) (by
    have := List.all_eq_true.1 hl g hg
    simpa using this)
  exact ⟨(e _ (by simp)).trans h.rbp, (e _ (by simp)).trans h.rbx, (e _ (by simp)).trans h.rcx, (e _ (by simp)).trans h.r13, (e _ (by simp)).trans h.r12, (e _ (by simp)).trans h.r14,
    (e _ (by simp)).trans h.r15⟩

/-- **A bit with a source** has its value. -/
theorem bit_of_srcR [Kraken.Labels] {env : Env} {S : SState} {r o c r' o' c' : Nat} (hc : c < 64) (h : srcR S r o c = some (r', o', c')) :
    ((loadSym S.mem r o 8).eval env).getLsbD c = ((Sym.load r' o' 8).eval env).getLsbD c' := by
  unfold srcR srcT at h
  split at h
  · rename_i r1 o1 n1 c1 he
    split at h
    · rename_i hn
      subst hn
      cases h
      exact getLsbD_of_bitIs env hc (by unfold bitIs; rw [he]; exact beq_self_eq_true _)
    · cases h
  · cases h

theorem rowOk_get {bs : List Nat} {z : Nat} : ∀ {n c : Nat} {B : ProverAsm.Witness.X64.Bits}, rowOk bs z n c B = true → ∀ i < n, srcT (B.at i) = some (0, 1280 + 8 * (permW bs z (c + i)).1, (permW bs z (c + i)).2)
  | 0, _, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | _ + 1, _, [], h, _, _ => nomatch h
  | n + 1, c, b :: B, h, i, hi => by
    simp only [rowOk, Bool.and_eq_true, ProverAsm.Witness.X64.Transpose.atLit_eq] at h
    cases i with
    | zero => exact eq_of_beq h.1
    | succ i =>
      have := rowOk_get h.2 i (Nat.lt_of_succ_lt_succ hi)
      rwa [Nat.add_assoc, Nat.add_comm 1 i] at this

theorem permOk_get {S : SState} {r base : Nat} {bs : List Nat} (h : PermOk S r base bs = true) {z c : Nat} (hz : z < 64) (hc : c < 64) :
    srcR S r (base + 8 * z) c = some (0, 1280 + 8 * (permW bs z c).1, (permW bs z c).2) := by
  have := rowOk_get (List.all_eq_true.1 h z (List.mem_range.2 hz)) c hc
  rwa [Nat.zero_add] at this

/-- **The stages give the columns.** -/
theorem col_of_src {R : ℕ → Part} {m k t : Nat} (ht : t < 64) {v : BitVec 64}
    (h : ∀ c < 64, v.getLsbD c = (BitVec.ofNat 64 (R (64 * k + gRow (thru bsL t c).1) m)).getLsbD (thru bsL t c).2) : v = colW R m k t := by
  refine BitVec.eq_of_getLsbD_eq fun c hc ↦ ?_
  obtain ⟨h1, h2, -⟩ := thru_ok t ht c hc
  rw [h c hc, h1, h2, colW, bit_transpose64 _ _ hc, UInt64.toBitVec_ofNat']

section
variable [Host] {L : Lay} {S' k : Nat} {C : Conf} {d0 : DataMem} {rb wv stp fo wts : BitVec 64} {nW task : Nat} {wt : F192}

theorem RowsAt.keep {R : ℕ → Part} {n : Nat} {d d' : DataMem} (h : RowsAt L R n d) (hn : n ≤ 192) {lim : List (Nat × Nat × Nat)} (hg : Geo L S' C) (hc : Chg L S' lim d d')
    (hl : ∀ p ∈ lim, p.1 < 4 ∧ p.2.2 ≤ sz p.1 ∧ p.1 ≠ 2) : RowsAt L R n d' := fun r hr i hi ↦
  (hg.w hc (by decide) (show 192 * r + 8 * i + 8 ≤ 36864 by omega) fun q hq ↦ ⟨(hl q hq).1, (hl q hq).2.1, fun e ↦ absurd e (hl q hq).2.2⟩).trans (h r hr i hi)

/-- A frame's word, in a walk whose frame region starts at RSP. -/
theorem env_fr {T : Tp} {rs : List Rk} {ret : BitVec 64} {m : MachineData} (u : Nat) : (Sym.load 0 u 8).eval (T.env L rs m ret) = L.w m.dmem 0 u := by
  have := env_w (T := T) (L := L) (rs := rs) (ret := ret) (m := m) (r := 0) (i := 0) (o := 0) (u := u) (n := T.f0) rfl
  rwa [Nat.zero_add] at this

theorem env_rsp {T : Tp} {rs : List Rk} {ret : BitVec 64} {m : MachineData} : (T.env L rs m ret).base 0 = L.F := by rw [env_base (x := .pl 0 0 T.f0) rfl]; exact BitVec.add_zero _

/-- A word of the frame that a walk leaves. -/
theorem Lf.fr {T : Tp} {rs : List Rk} {ret : BitVec 64} {m : MachineData} {lf : Leaf} {sx : MachineState} (h : Lf k T L rs ret m lf sx) {u : Nat} (hu : u + 8 ≤ T.f0) :
    L.w sx.data.dmem 0 u = (loadSym lf.S.mem 0 u 8).eval (T.env L rs m ret) := by
  have := h.w (r := 0) (i := 0) (o := 0) (n := T.f0) (u := u) rfl hu
  rwa [Nat.zero_add] at this

/-! ## A column -/

/-- **The rows gathered** (`1492 → 1686`). -/
theorem gat_step (B : Body L S' C k d0) {R : ℕ → Part} {m c : Nat} (hm : m < 24) (hc : c < 3) {s0 : MachineState} (h0 : At L S' k d0 1492 s0)
    (rsi : reg s0.data .rsi = BitVec.ofNat 64 c) (r9 : reg s0.data .r9 = BitVec.ofNat 64 (512 * c)) (rdx : reg s0.data .rdx = L.rows + BitVec.ofNat 64 (8 * m))
    (hR : RowsAt L R 192 s0.data.dmem) {P : MachineState → Prop}
    (cont : ∀ s1, At L S' k d0 1686 s1 → Kr [.rax, .rsi, .r10] s0.data s1.data → reg s1.data .rsi = BitVec.ofNat 64 (c + 1) → reg s1.data .r10 = BitVec.ofNat 64 (512 * (c + 1)) →
      Chg L S' [(0, 1280, 1792), (0, 7648 + 512 * c, 7648 + 512 * c + 512)] s0.data.dmem s1.data.dmem → Src L [] (fun i ↦ BitVec.ofNat 64 (R (64 * c + gRow i) m)) s1.data.dmem →
      Eventually C.tr P s1) : Eventually C.tr P s0 := by
  have hg := B.geo
  let rs : List Rk := [.pl 0 (7648 + 512 * c) 512, .pl 2 (12288 * c + 8 * m) 12104]
  have hT : gatT.Ok L S' C d0 rs := by
    refine ⟨fun q hq ↦ ?_, rfl, ?_, fun i a n h ↦ ?_, by decide⟩
    · simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨by decide, by decide, show 7648 + 512 * c + 512 ≤ 10752 by omega⟩
      · exact ⟨by decide, by decide, show 12288 * c + 8 * m + 12104 ≤ 36864 by omega⟩
    · simp [rs, Rk.Off, gatT]; omega
    · rcases i with _ | _ | i <;> simp [rs] at h ⊢
  have e1 : Ev (gatT.env L rs s0.data 0) (.reg .rsi) c := rsi
  have e9 : Ev (gatT.env L rs s0.data 0) (.reg .r9) (512 * c) := r9
  refine gatT.go hg B.cs B.code h0.live hT (by decide) h0.rsp (fun _ h ↦ (nomatch h)) (fun q hq ↦ ?_) (fun _ h ↦ (nomatch h)) (fun _ h ↦ (nomatch h)) (ret := 0) wGat (fun lf hlf ↦ ?_) h0.pc
    fun lf hlf s1 hL ↦ ?_
  · simp only [gatT, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · rw [env_base (x := .pl 0 (7648 + 512 * c) 512) rfl]
      refine (Ev.ptr (env := gatT.env L rs s0.data 0) (a := .ptr 0 0) (p := L.F) (by show (gatT.env L rs s0.data 0).base 0 + 0#64 = _; rw [env_rsp, BitVec.add_zero]) e9).trans ?_
      have := off_back L.F (512 * c) 7648
      rw [Nat.add_comm (512 * c)] at this
      exact this
    · rw [env_base (x := .pl 2 (12288 * c + 8 * m) 12104) rfl]
      refine (Ev.ptr (env := gatT.env L rs s0.data 0) (a := .reg .rdx) rdx ((e1.add (e1.mul 2)).shl (m := 12) (by decide))).trans ?_
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * m + (c + c * 2) * 2 ^ 12 = 12288 * c + 8 * m by omega]
      exact (BitVec.add_zero _).symm
  · obtain rfl := List.mem_singleton.1 hlf
    trivial
  obtain rfl := List.mem_singleton.1 hlf
  obtain ⟨g1, g2, g3, g4⟩ := gat_regs
  have hc' : Chg L S' [(0, 1280, 1792), (0, 7648 + 512 * c, 7648 + 512 * c + 512)] s0.data.dmem s1.data.dmem := hL.chg g4 fun p hp ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨0, 0, 1792, rfl, _, List.mem_cons_self, rfl, by decide, by decide⟩
    · exact ⟨0, 7648 + 512 * c, 512, rfl, _, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl, Nat.le_refl _, Nat.le_refl _⟩
  refine cont s1 (hL.at' rfl g1 h0.df h0.live hc' fun p hp ↦ ?_) (hL.kr g1) ((hL.reg g2).trans (e1.add (.lit 1))) ((hL.reg g3).trans ((e9.add (.lit 512)).trans
    (by rw [show 512 * c + 512 = 512 * (c + 1) by omega]))) hc' fun z hz b _ ↦ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by decide, by decide⟩
    · exact ⟨show 0 < 4 by decide, show 7648 + 512 * c + 512 ≤ 10752 by omega⟩
  · have hz' : gRow z < 64 := by unfold gRow; omega
    rw [hL.fr (show 1280 + 8 * z + 8 ≤ 1792 by omega), gat_sym z hz, env_w (r := 2) (i := 2) (o := 12288 * c + 8 * m) (n := 12104) rfl,
      show 12288 * c + 8 * m + 192 * gRow z = 192 * (64 * c + gRow z) + 8 * m by omega, hR _ (by omega) m hm]
    rfl

/-- **A stage of swaps**. -/
theorem sw_step (B : Body L S' C k d0) {n i j : Nat} {regs : List (Reg64 × Sym)} {S : SState} (hn : n ∈ lcpiNs)
    (hw : runZ code jumps [j] 0 i (swT n regs).tpl.S = some [⟨[], S, .at j⟩]) (hk : keepBut S [.rax, .r11, .r15] = true)
    (h15 : S.reg .r15 = some (.reg .r15) ∨ S.reg .r15 = some (.ptr 0 1536)) (hreg : ∀ p ∈ regs, p = (.r15, .ptr 0 1536)) (hwr : writesWithin S [(0, 1280, 1792)] = true) {bs : List Nat}
    (hp : PermOk S 0 1280 bs = true) {s0 : MachineState} (h0 : At L S' k d0 i s0) (r15 : reg s0.data .r15 = L.F + BitVec.ofNat 64 1536) {l : List (List Nat)} {W : Nat → BitVec 64}
    (hS : Src L l W s0.data.dmem) {P : MachineState → Prop}
    (cont : ∀ s1, At L S' k d0 j s1 → Kr [.rax, .r11] s0.data s1.data → Chg L S' [(0, 1280, 1792)] s0.data.dmem s1.data.dmem → Src L (bs :: l) W s1.data.dmem → Eventually C.tr P s1) :
    Eventually C.tr P s0 := by
  have hT : (swT n regs).Ok L S' C d0 [] := ⟨fun _ h ↦ (nomatch h), rfl, List.pairwise_singleton _ _, fun _ _ _ h ↦ (nomatch h), ⟨(by decide : 0 < 1792), (by decide : 1792 ≤ 10752)⟩⟩
  have v15 : (Sym.ptr 0 1536).eval ((swT n regs).env L [] s0.data 0) = L.F + BitVec.ofNat 64 1536 := by
    show ((swT n regs).env L [] s0.data 0).base 0 + _ = _
    rw [env_rsp]
    rfl
  refine (swT n regs).go B.geo B.cs B.code h0.live hT (fun q hq ↦ by rw [List.mem_singleton.1 hq]; exact hn) h0.rsp (fun q hq ↦ by rw [hreg q hq]; exact r15.trans v15.symm)
    (fun _ h ↦ (nomatch h)) (fun _ h ↦ (nomatch h)) (fun _ h ↦ (nomatch h)) (ret := 0) hw (fun lf hlf ↦ by rw [List.mem_singleton.1 hlf]; trivial) h0.pc fun lf hlf s1 hL ↦ ?_
  obtain rfl := List.mem_singleton.1 hlf
  have hc : Chg L S' [(0, 1280, 1792)] s0.data.dmem s1.data.dmem := hL.chg hwr fun p hp ↦ by
    obtain rfl := List.mem_singleton.1 hp
    exact ⟨0, 0, 1792, rfl, _, List.mem_singleton_self _, rfl, by decide, by decide⟩
  have kr := hL.kr hk
  refine cont s1 (hL.at' rfl hk h0.df h0.live hc fun p hp ↦ by obtain rfl := List.mem_singleton.1 hp; exact ⟨by decide, by decide⟩) (fun g x y ↦ ?_) hc fun z hz b hb ↦ ?_
  · by_cases hg : g = .r15
    · subst hg
      rcases h15 with h15 | h15
      · exact hL.reg h15
      · exact (hL.reg h15).trans (v15.trans r15.symm)
    · refine kr g x ?_
      simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_false_iff] at y ⊢
      exact ⟨y.1, y.2, by cases e : g == Reg64.r15 with | false => rfl | true => exact absurd (Reg64.eq_of_beq e) hg⟩
  · rw [hL.fr (show 1280 + 8 * z + 8 ≤ 1792 by omega), bit_of_srcR hb (permOk_get hp hz hb), env_fr]
    exact hS _ (permW_lt bs z b).1 _ (permW_lt bs z b).2

/-- **The last step** (`1352 → 1492`, `1804`): the column stored. -/
theorem fix_step (B : Body L S' C k d0) {R : ℕ → Part} {m c : Nat} (hc : c < 3) {s0 : MachineState} (h0 : At L S' k d0 1352 s0)
    (r9 : reg s0.data .r9 = BitVec.ofNat 64 (512 * c)) (r10 : reg s0.data .r10 = BitVec.ofNat 64 (512 * (c + 1)))
    (hS : Src L (bsL.drop 1) (fun i ↦ BitVec.ofNat 64 (R (64 * c + gRow i) m)) s0.data.dmem) (hC : ColAt L R m c s0.data.dmem) {P : MachineState → Prop}
    (cont : ∀ s1, At L S' k d0 (if c = 2 then 1804 else 1492) s1 → Kr [.r9] s0.data s1.data → reg s1.data .r9 = BitVec.ofNat 64 (512 * (c + 1)) →
      Chg L S' (frl flCol) s0.data.dmem s1.data.dmem → ColAt L R m (c + 1) s1.data.dmem → Eventually C.tr P s1) : Eventually C.tr P s0 := by
  have hg := B.geo
  let rs : List Rk := [.pl 0 (7648 + 512 * c) 512]
  have hT : fixT.Ok L S' C d0 rs := by
    refine ⟨fun q hq ↦ ?_, rfl, ?_, fun i a n h ↦ ?_, by decide⟩
    · obtain rfl := List.mem_singleton.1 hq
      exact ⟨by decide, by decide, show 7648 + 512 * c + 512 ≤ 10752 by omega⟩
    · simp [rs, Rk.Off, fixT]; omega
    · rcases i with _ | i <;> simp [rs] at h ⊢
  refine fixT.go hg B.cs B.code h0.live hT (by decide) h0.rsp (fun _ h ↦ (nomatch h)) (fun q hq ↦ ?_) (fun _ h ↦ (nomatch h)) (fun _ h ↦ (nomatch h)) (ret := 0) wFix (fun lf hlf ↦ ?_) h0.pc
    fun lf hlf s1 hL ↦ ?_
  · obtain rfl := List.mem_singleton.1 hq
    rw [env_base (x := .pl 0 (7648 + 512 * c) 512) rfl]
    refine (Ev.ptr (env := fixT.env L rs s0.data 0) (a := .ptr 0 0) (b := .reg .r9) (p := L.F) (by show (fixT.env L rs s0.data 0).base 0 + 0#64 = _; rw [env_rsp, BitVec.add_zero]) r9).trans ?_
    have := off_back L.F (512 * c) 7648
    rw [Nat.add_comm (512 * c)] at this
    exact this
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;> trivial
  obtain ⟨g1, g2, g3⟩ := fix_regs
  have hq := Ev.eq (env := fixT.env L rs s0.data 0) (a := .reg .r10) (n := 512 * (c + 1)) r10 (.lit 1536) (by omega) (by decide)
  have key : lf.S = wFix.S0 → lf.stop = .at (if c = 2 then 1804 else 1492) → Eventually C.tr P s1 := fun hSS hst ↦ by
    rw [← hSS] at g1 g2 g3
    have hc' : Chg L S' [(0, 32, 64), (0, 448, 512), (0, 7648 + 512 * c, 7648 + 512 * c + 512)] s0.data.dmem s1.data.dmem := hL.chg g3 fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨0, 0, 1792, rfl, (0, 32, 64), by simp, rfl, by decide, by decide⟩
      · exact ⟨0, 0, 1792, rfl, (0, 448, 512), by simp, rfl, by decide, by decide⟩
      · exact ⟨0, 7648 + 512 * c, 512, rfl, (0, 7648 + 512 * c, 7648 + 512 * c + 512), by simp, rfl, Nat.le_refl _, Nat.le_refl _⟩
    have hc2 : Chg L S' (frl flCol) s0.data.dmem s1.data.dmem := hc'.mono fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨(0, 32, 64), by decide, rfl, by decide, by decide⟩
      · exact ⟨(0, 448, 512), by decide, rfl, by decide, by decide⟩
      · exact ⟨(0, 7648, 9184), by decide, rfl, show 7648 ≤ 7648 + 512 * c by omega, show 7648 + 512 * c + 512 ≤ 9184 by omega⟩
    refine cont s1 (hL.at' hst g1 h0.df h0.live hc2 flCol_ok) (hL.kr g1) ((hL.reg g2).trans r10) hc2 fun j hj t ht ↦ ?_
    by_cases hjc : j = c
    · subst hjc
      refine col_of_src ht fun b hb ↦ ?_
      have hp := permOk_get sw_perm.2.2.2.2 ht hb
      rw [Nat.zero_add, ← hSS] at hp
      rw [hL.w (r := 1) (i := 0) (o := 7648 + 512 * j) (n := 512) rfl (by omega), bit_of_srcR hb hp, env_fr]
      exact hS _ (permW_lt _ t b).1 _ (permW_lt _ t b).2
    · rw [← hC j (by omega) t ht]
      refine hg.w hc' (by decide) (show 7648 + 512 * j + 8 * t + 8 ≤ 10752 by omega) fun p hp ↦ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact ⟨by decide, by decide, fun _ ↦ .inl (show 64 ≤ 7648 + 512 * j + 8 * t by omega)⟩
      · exact ⟨by decide, by decide, fun _ ↦ .inl (show 512 ≤ 7648 + 512 * j + 8 * t by omega)⟩
      · exact ⟨show 0 < 4 by decide, show 7648 + 512 * c + 512 ≤ 10752 by omega, fun _ ↦ .inr (show 7648 + 512 * j + 8 * t + 8 ≤ 7648 + 512 * c by omega)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · have h5 := hq.symm.trans (cond1 hL.conds)
    exact key rfl (by rw [ite_eq_left (by simp at h5; omega)])
  · have h5 := hq.symm.trans (cond1 hL.conds)
    exact key rfl (by rw [ite_eq_right (by simp at h5; omega)])

/-- **A column** (`1492 → 1492`, `1804`). -/
theorem col_step (B : Body L S' C k d0) {R : ℕ → Part} {m c : Nat} (hm : m < 24) (hc : c < 3) {s0 : MachineState} (h0 : At L S' k d0 1492 s0) (w0 : WrdR L rb wv stp fo task s0.data)
    (rsi : reg s0.data .rsi = BitVec.ofNat 64 c) (r9 : reg s0.data .r9 = BitVec.ofNat 64 (512 * c)) (rdx : reg s0.data .rdx = L.rows + BitVec.ofNat 64 (8 * m))
    (hR : RowsAt L R 192 s0.data.dmem) (hC : ColAt L R m c s0.data.dmem) {P : MachineState → Prop}
    (cont : ∀ s1, At L S' k d0 (if c = 2 then 1804 else 1492) s1 → Kr [.rax, .rsi, .r9, .r10, .r11] s0.data s1.data → reg s1.data .rsi = BitVec.ofNat 64 (c + 1) →
      reg s1.data .r9 = BitVec.ofNat 64 (512 * (c + 1)) → Chg L S' (frl flCol) s0.data.dmem s1.data.dmem → ColAt L R m (c + 1) s1.data.dmem → Eventually C.tr P s1) :
    Eventually C.tr P s0 := by
  have hg := B.geo
  obtain ⟨p8, p4, p2, p1, -⟩ := sw_perm
  obtain ⟨r1, r2, r3, r4⟩ := sw_regs
  have ks := sw_keep
  refine gat_step B hm hc h0 rsi r9 rdx hR fun s1 h1 k1 i1 j1 c1 S1 ↦ ?_
  have f1 : reg s1.data .r15 = L.F + BitVec.ofNat 64 1536 := (k1 _ (by decide) rfl).trans w0.r15
  refine sw_step B (by decide) wS8 r1 (.inr r2) (fun p hp ↦ List.mem_singleton.1 hp) (r4 _ (by simp)) p8 h1 f1 S1 fun s2 h2 k2 c2 S2 ↦ ?_
  have f2 := (k2 .r15 (by decide) rfl).trans f1
  refine sw_step B (by decide) wS4 (ks _ (by simp)).1 (.inl (ks _ (by simp)).2) (fun p hp ↦ (nomatch hp)) (r4 _ (by simp)) p4 h2 f2 S2 fun s3 h3 k3 c3 S3 ↦ ?_
  have f3 := (k3 .r15 (by decide) rfl).trans f2
  refine sw_step B (by decide) wS2 (ks _ (by simp)).1 (.inl (ks _ (by simp)).2) (fun p hp ↦ (nomatch hp)) (r4 _ (by simp)) p2 h3 f3 S3 fun s4 h4 k4 c4 S4 ↦ ?_
  have f4 := (k4 .r15 (by decide) rfl).trans f3
  refine sw_step B (by decide) wS1 (ks _ (by simp)).1 (.inl (ks _ (by simp)).2) (fun p hp ↦ (nomatch hp)) (r4 _ (by simp)) p1 h4 f4 S4 fun s5 h5 k5 c5 S5 ↦ ?_
  have k15 : Kr [.rax, .r11] s1.data s5.data := fun g x y ↦ (k5 g x y).trans ((k4 g x y).trans ((k3 g x y).trans (k2 g x y)))
  have c15 : Chg L S' [(0, 1280, 1792)] s1.data.dmem s5.data.dmem := ((c2.join c3).join c4).join c5
  have hC5 : ColAt L R m c s5.data.dmem := fun j hj t ht ↦ by
    rw [← hC j hj t ht]
    refine (hg.w c15 (by decide) (show 7648 + 512 * j + 8 * t + 8 ≤ 10752 by omega) fun p hp ↦ ?_).trans (hg.w c1 (by decide) (show 7648 + 512 * j + 8 * t + 8 ≤ 10752 by omega) fun p hp ↦ ?_)
    · obtain rfl := List.mem_singleton.1 hp
      exact ⟨by decide, by decide, fun _ ↦ .inl (show 1792 ≤ 7648 + 512 * j + 8 * t by omega)⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨by decide, by decide, fun _ ↦ .inl (show 1792 ≤ 7648 + 512 * j + 8 * t by omega)⟩
      · exact ⟨show 0 < 4 by decide, show 7648 + 512 * c + 512 ≤ 10752 by omega, fun _ ↦ .inr (show 7648 + 512 * j + 8 * t + 8 ≤ 7648 + 512 * c by omega)⟩
  refine fix_step B hc h5 (((k15 .r9 (by decide) rfl).trans (k1 .r9 (by decide) rfl)).trans r9) ((k15 .r10 (by decide) rfl).trans j1) S5 hC5 fun s6 h6 k6 e6 c6 C6 ↦ ?_
  refine cont s6 h6 (fun g x y ↦ ?_) (((k6 .rsi (by decide) rfl).trans (k15 .rsi (by decide) rfl)).trans i1) e6 (((c1.mono fun p hp ↦ ?_).join (c15.mono fun p hp ↦ ?_)).join c6) C6
  · simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_false_iff] at y
    obtain ⟨y1, y2, y3, y4, y5⟩ := y
    exact (k6 g x (by simp [y3])).trans ((k15 g x (by simp [y1, y5])).trans (k1 g x (by simp [y1, y2, y4])))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨(0, 1280, 1792), by decide, rfl, Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨(0, 7648, 9184), by decide, rfl, show 7648 ≤ 7648 + 512 * c by omega, show 7648 + 512 * c + 512 ≤ 9184 by omega⟩
  · obtain rfl := List.mem_singleton.1 hp
    exact ⟨(0, 1280, 1792), by decide, rfl, Nat.le_refl _, Nat.le_refl _⟩

/-- **The three columns** (`1492 → 1804`). -/
theorem col_loop (B : Body L S' C k d0) {R : ℕ → Part} {m : Nat} (hm : m < 24) {s0 : MachineState} (w0 : WrdR L rb wv stp fo task s0.data)
    (rdx : reg s0.data .rdx = L.rows + BitVec.ofNat 64 (8 * m)) (hR : RowsAt L R 192 s0.data.dmem) {P : MachineState → Prop}
    (cont : ∀ s1, At L S' k d0 1804 s1 → Kr [.rax, .rsi, .r9, .r10, .r11] s0.data s1.data → Chg L S' (frl flCol) s0.data.dmem s1.data.dmem → ColAt L R m 3 s1.data.dmem →
      Eventually C.tr P s1) :
    ∀ c, c < 3 → ∀ s, At L S' k d0 1492 s → Kr [.rax, .rsi, .r9, .r10, .r11] s0.data s.data → Chg L S' (frl flCol) s0.data.dmem s.data.dmem →
      reg s.data .rsi = BitVec.ofNat 64 c → reg s.data .r9 = BitVec.ofNat 64 (512 * c) → ColAt L R m c s.data.dmem → Eventually C.tr P s := by
  intro c hc s h kr hch rsi r9 hC
  have hR1 : RowsAt L R 192 s.data.dmem := hR.keep (Nat.le_refl _) B.geo hch (by decide)
  refine col_step B hm hc h (w0.keep kr rfl) rsi r9 ((kr .rdx (by decide) rfl).trans rdx) hR1 hC fun s1 h1 k1 e1 e2 c1 C1 ↦ ?_
  have kr1 : Kr [.rax, .rsi, .r9, .r10, .r11] s0.data s1.data := fun g x y ↦ (k1 g x y).trans (kr g x y)
  by_cases h2 : c = 2
  · subst h2
    exact cont s1 h1 kr1 (hch.join c1) C1
  · rw [ite_eq_right h2] at h1
    exact col_loop B hm w0 rdx hR cont (c + 1) (by omega) s1 h1 kr1 (hch.join c1) e1 e2 C1
termination_by c => 3 - c

/-! ## The products -/

section
variable {env : Env}

theorem ev_xS (a b : Sym) : (xS a b).eval env = a.eval env ^^^ b.eval env := by simp [xS, Sym.eval, BinOp.apply]
theorem ev_clmul (a b : Sym) : (Sym.bin .clmul .W64 a b).eval env = lo (a.eval env) (b.eval env) := Value.ev_cl a b
theorem ev_clmulhi (a b : Sym) : (Sym.bin .clmulhi .W64 a b).eval env = hi (a.eval env) (b.eval env) := Value.ev_ch a b

/-- **The product on symbols is `mulUnreduced`'s.** -/
theorem prd_eval {a b : F192} (ha : ∀ i < 3, (Sym.load 2 (8 * i) 8).eval env = [a.c0, a.c1, a.c2].getD i 0)
    (hb : ∀ i < 3, (Sym.load 3 (512 * i) 8).eval env = [b.c0, b.c1, b.c2].getD i 0) : ∀ j < 6, (prdS j).eval env = qOf (mulUnreduced a b) j := by
  have a0 := ha 0 (by decide); have a1 := ha 1 (by decide); have a2 := ha 2 (by decide)
  have b0 := hb 0 (by decide); have b1 := hb 1 (by decide); have b2 := hb 2 (by decide)
  simp only [List.getD_cons_zero, List.getD_cons_succ] at a0 a1 a2 b0 b1 b2
  obtain ⟨q0, q1, q2, q3, q4, q5⟩ := qOf_mul a b
  intro j hj
  interval_cases j
  · rw [q0]
    show (xS _ _).eval env = _
    simp only [ev_xS, a0, a1, a2, b0, b1, b2, BitVec.xor_assoc, ite_true, ev_clmul]
  · rw [q1]
    show (xS _ _).eval env = _
    simp only [ev_xS, a0, a1, a2, b0, b1, b2, BitVec.xor_assoc, show ∀ x y, (if 1 % 2 = 0 then Sym.bin .clmul .W64 x y else .bin .clmulhi .W64 x y) = .bin .clmulhi .W64 x y from fun _ _ ↦ rfl, ev_clmulhi]
  · rw [q2]
    show (xS _ _).eval env = _
    simp only [ev_xS, a0, a1, a2, b0, b1, b2, BitVec.xor_assoc, ite_true, ev_clmul]
  · rw [q3]
    show (xS _ _).eval env = _
    simp only [ev_xS, a0, a1, a2, b0, b1, b2, BitVec.xor_assoc, show ∀ x y, (if 3 % 2 = 0 then Sym.bin .clmul .W64 x y else .bin .clmulhi .W64 x y) = .bin .clmulhi .W64 x y from fun _ _ ↦ rfl, ev_clmulhi]
  · rw [q4]
    show (xS _ _).eval env = _
    simp only [ev_xS, a0, a1, a2, b0, b1, b2, BitVec.xor_assoc, ite_true, ev_clmul]
  · rw [q5]
    show (xS _ _).eval env = _
    simp only [ev_xS, a0, a1, a2, b0, b1, b2, BitVec.xor_assoc, show ∀ x y, (if 5 % 2 = 0 then Sym.bin .clmul .W64 x y else .bin .clmulhi .W64 x y) = .bin .clmulhi .W64 x y from fun _ _ ↦ rfl, ev_clmulhi]

end

/-- What the products write. -/
abbrev limPrd : List (Nat × Nat × Nat) := [(0, 0, 8), (3, 0, sumsBytes)]

omit [Host] in
theorem limPrd_ok : LimOk limPrd := fun p hp ↦ by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> exact ⟨by decide, by decide⟩

/-- **A product added to its sum** (`1814 → 1814`, `1343`, `1863`). -/
theorem prd_step (B : Body L S' C k d0) {wE : E} (Q : Ptr2 L S' C d0 fo wv wts nW task (toF wE)) {R : ℕ → Part} {m t : Nat} (hm : m < 24) (ht : t < 64) {s0 : MachineState}
    (h0 : At L S' k d0 1814 s0) (w0 : WrdR L rb wv stp fo task s0.data) (rax : reg s0.data .rax = L.F + BitVec.ofNat 64 (8672 + 8 * t)) (rdx : reg s0.data .rdx = BitVec.ofNat 64 (48 * t))
    (r8 : reg s0.data .r8 = BitVec.ofNat 64 (m + 1)) (f0 : L.w s0.data.dmem 0 0 = L.sums + BitVec.ofNat 64 (3072 * m + 32)) (hC : ColAt L R m 3 s0.data.dmem)
    {s : ℕ → F192Unreduced} (hs : SumsAt L s s0.data.dmem) {P : MachineState → Prop}
    (cont : ∀ s1, At L S' k d0 (if t = 63 then if m = 23 then 1863 else 1343 else 1814) s1 → Kr [.rax, .rdx, .rsi, .rdi, .r9, .r10, .r11] s0.data s1.data →
      reg s1.data .rax = L.F + BitVec.ofNat 64 (8672 + 8 * (t + 1)) → reg s1.data .rdx = BitVec.ofNat 64 (48 * (t + 1)) → Chg L S' limPrd s0.data.dmem s1.data.dmem →
      L.w s1.data.dmem 0 0 = L.sums + BitVec.ofNat 64 (3072 * (if t = 63 then m + 1 else m) + 32) → SumsAt L (sumStep wE R m s t) s1.data.dmem → Eventually C.tr P s1) :
    Eventually C.tr P s0 := by
  have hg := B.geo
  let rs : List Rk := [.fx wv 24, .fx (wts + BitVec.ofNat 64 (24 * task)) 24, .pl 0 (7648 + 8 * t) 1032, .pl 3 (3072 * m + 48 * t) 48]
  have hT : prdT.Ok L S' C d0 rs := by
    refine ⟨fun q hq ↦ ?_, rfl, ?_, fun i a n h ↦ ?_, by decide⟩
    · simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact Q.rWv
      · exact Q.rWt
      · exact ⟨by decide, by decide, show 7648 + 8 * t + 1032 ≤ 10752 by omega⟩
      · exact ⟨by decide, by decide, show 3072 * m + 48 * t + 48 ≤ 73728 by omega⟩
    · simp [rs, Rk.Off, prdT]; omega
    · rcases i with _ | _ | _ | _ | i <;> simp [rs, prdT] at h ⊢
  have hlt : task < 2 ^ 64 := Nat.lt_trans Q.lt Q.nW64
  have ebx : Ev (prdT.env L rs s0.data 0) (.reg .rbx) task := w0.rbx
  have edx : Ev (prdT.env L rs s0.data 0) (.reg .rdx) (48 * t) := rdx
  have e18 : (Sym.load 1 8 8).eval (prdT.env L rs s0.data 0) = wts := Q.rWv.ld rfl h0.live (by decide) Q.wtP
  have e116 : Ev (prdT.env L rs s0.data 0) (.load 1 16 8) nW := Q.rWv.ld rfl h0.live (by decide) Q.wtL
  have e0 : (Sym.load 0 0 8).eval (prdT.env L rs s0.data 0) = L.sums + BitVec.ofNat 64 (3072 * m + 32) := (env_fr 0).trans f0
  refine prdT.go hg B.cs B.code h0.live hT (by decide) h0.rsp (fun _ h ↦ (nomatch h)) (fun q hq ↦ ?_) (fun _ h ↦ (nomatch h)) (fun _ h ↦ (nomatch h)) (ret := 0) wPrd (fun lf hlf ↦ ?_) h0.pc
    fun lf hlf s1 hL ↦ ?_
  · simp only [prdT, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · rw [env_base (x := .fx wv 24) rfl]
      exact w0.rcx.trans (BitVec.add_zero _).symm
    · rw [env_base (x := .fx (wts + BitVec.ofNat 64 (24 * task)) 24) rfl]
      refine (Ev.ptr (env := prdT.env L rs s0.data 0) e18 ((ebx.add (ebx.mul 2)).mul 8)).trans ?_
      rw [show (task + task * 2) * 8 = 24 * task by omega]
      exact (BitVec.add_zero _).symm
    · rw [env_base (x := .pl 0 (7648 + 8 * t) 1032) rfl]
      refine rax.trans ?_
      show _ = L.F + BitVec.ofNat 64 (7648 + 8 * t) + BitVec.ofNat 64 1024
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 7648 + 8 * t + 1024 = 8672 + 8 * t by omega]
    · rw [env_base (x := .pl 3 (3072 * m + 48 * t) 48) rfl]
      refine (Ev.ptr (env := prdT.env L rs s0.data 0) e0 edx).trans ?_
      show _ = L.sums + BitVec.ofNat 64 (3072 * m + 48 * t) + BitVec.ofNat 64 32
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add, show 3072 * m + 32 + 48 * t = 3072 * m + 48 * t + 32 by omega]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl | rfl | rfl <;> trivial
  have q1 := eval_not (ebx.ult e116 hlt Q.nW64)
  have q2 := eval_not (((Ev.lit 48).add edx).eq (.lit 3072) (by omega) (by decide))
  have q3 := eval_not (Ev.eq (env := prdT.env L rs s0.data 0) (a := .reg .r8) (n := m + 1) r8 (.lit 24) (by omega) (by decide))
  have pv := prd_eval (env := prdT.env L rs s0.data 0) (a := toF wE) (b := ⟨colW R m 0 t, colW R m 1 t, colW R m 2 t⟩)
    (fun i hi ↦ (Q.rWt.ld (r := 2) (o := 8 * i) rfl h0.live (by omega) (Q.wt i hi))) fun i hi ↦ by
      rw [env_w (r := 3) (i := 0) (o := 7648 + 8 * t) (n := 1032) rfl, show 7648 + 8 * t + 512 * i = 7648 + 512 * i + 8 * t by omega, hC i hi t ht]
      interval_cases i <;> rfl
  have mem : lf.S ∈ [wPrd.S1, wPrd.S2] → Chg L S' [(0, 0, 8), (3, 3072 * m + 48 * t, 3072 * m + 48 * t + 48)] s0.data.dmem s1.data.dmem →
      SumsAt L (sumStep wE R m s t) s1.data.dmem := fun hS hc n hn j hj ↦ by
    have hx := prd_mem.2.2.2 _ hS j hj
    by_cases hnt : n = 64 * m + t
    · subst hnt
      rw [show 48 * (64 * m + t) + 8 * j = 3072 * m + 48 * t + 8 * j by omega, hL.w (r := 4) (i := 3) (o := 3072 * m + 48 * t) (n := 48) rfl (by omega),
        XorForm.eval_eq_of_check _ hx, ev_xS, pv j hj, env_w (r := 4) (i := 3) (o := 3072 * m + 48 * t) (n := 48) rfl,
        show 3072 * m + 48 * t + 8 * j = 48 * (64 * m + t) + 8 * j by omega, hs _ hn j hj, sumStep, Function.update_self, BitVec.xor_comm]
      exact (qOf_uxor _ _ hj).symm
    · rw [sumStep, Function.update_of_ne hnt, ← hs n hn j hj]
      refine hg.w hc (by decide) (show 48 * n + 8 * j + 8 ≤ 73728 by omega) fun p hp ↦ ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨by decide, by decide, fun h ↦ absurd h (show (0 : Nat) ≠ 3 by decide)⟩
      · refine ⟨show 3 < 4 by decide, show 3072 * m + 48 * t + 48 ≤ 73728 by omega, fun _ ↦ ?_⟩
        dsimp only
        omega
  have wide : Chg L S' [(0, 0, 8), (3, 3072 * m + 48 * t, 3072 * m + 48 * t + 48)] s0.data.dmem s1.data.dmem → Chg L S' limPrd s0.data.dmem s1.data.dmem := fun hc ↦ hc.mono fun p hp ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨(0, 0, 8), by decide, rfl, Nat.le_refl _, Nat.le_refl _⟩
    · exact ⟨(3, 0, sumsBytes), by decide, rfl, Nat.zero_le _, show 3072 * m + 48 * t + 48 ≤ 73728 by omega⟩
  have rg : lf.S ∈ [wPrd.S1, wPrd.S2] → Kr [.rax, .rdx, .rsi, .rdi, .r9, .r10, .r11] s0.data s1.data ∧ reg s1.data .rax = L.F + BitVec.ofNat 64 (8672 + 8 * (t + 1)) ∧
      reg s1.data .rdx = BitVec.ofNat 64 (48 * (t + 1)) := fun hS ↦ by
    obtain ⟨g1, g2, g3⟩ := prd_regs _ hS
    refine ⟨hL.kr g1, (hL.reg g2).trans ?_, (hL.reg g3).trans (((Ev.lit 48).add edx).trans (by rw [show 48 + 48 * t = 48 * (t + 1) by omega]))⟩
    show ext .W64 (low .W64 (BitVec.ofNat 64 8) + low .W64 (reg s0.data .rax)) = _
    rw [low_W64, low_W64, ext_W64, rax, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, show 8672 + 8 * t + 8 = 8672 + 8 * (t + 1) by omega]
  have last : lf.S = wPrd.S2 → t = 63 → lf.stop = .at (if m = 23 then 1863 else 1343) → Eventually C.tr P s1 := fun hS h63 hst ↦ by
    have hm2 : lf.S ∈ [wPrd.S1, wPrd.S2] := by rw [hS]; simp
    have hc : Chg L S' [(0, 0, 8), (3, 3072 * m + 48 * t, 3072 * m + 48 * t + 48)] s0.data.dmem s1.data.dmem := hL.chg (hS ▸ prd_mem.2.1) fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨0, 0, 32, rfl, _, List.mem_cons_self, rfl, by decide, by decide⟩
      · exact ⟨3, 3072 * m + 48 * t, 48, rfl, _, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl, Nat.le_refl _, Nat.le_refl _⟩
    obtain ⟨k1, k2, k3⟩ := rg hm2
    refine cont s1 (by rw [ite_eq_left h63]; exact hL.at' hst (prd_regs _ hm2).1 h0.df h0.live (wide hc) limPrd_ok) k1 k2 k3 (wide hc) ?_ (mem hm2 hc)
    rw [hL.fr (u := 0) (by decide), hS, prd_mem.2.2.1, ite_eq_left h63]
    show ext .W64 (low .W64 (BitVec.ofNat 64 3072) + low .W64 ((Sym.load 0 0 8).eval _)) = _
    rw [low_W64, low_W64, ext_W64, e0, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, show 3072 * m + 32 + 3072 = 3072 * (m + 1) + 32 by omega]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl | rfl
  · have := q1.symm.trans (cond1 hL.conds)
    have hl := Q.lt
    simp at this; omega
  · have h63 : t ≠ 63 := by have := q2.symm.trans (cond1 hL.conds); simp at this; omega
    have hm2 : wPrd.S1 ∈ [wPrd.S1, wPrd.S2] := by simp
    have hc : Chg L S' [(0, 0, 8), (3, 3072 * m + 48 * t, 3072 * m + 48 * t + 48)] s0.data.dmem s1.data.dmem := hL.chg prd_mem.1 fun p hp ↦ by
      obtain rfl := List.mem_singleton.1 hp
      exact ⟨3, 3072 * m + 48 * t, 48, rfl, _, List.mem_cons_of_mem _ (List.mem_singleton_self _), rfl, Nat.le_refl _, Nat.le_refl _⟩
    obtain ⟨k1, k2, k3⟩ := rg hm2
    refine cont s1 (by rw [ite_eq_right h63]; exact hL.at' rfl (prd_regs _ hm2).1 h0.df h0.live (wide hc) limPrd_ok) k1 k2 k3 (wide hc) ?_ (mem hm2 hc)
    have hc3 : Chg L S' [(3, 3072 * m + 48 * t, 3072 * m + 48 * t + 48)] s0.data.dmem s1.data.dmem := hL.chg prd_mem.1 fun p hp ↦ by
      obtain rfl := List.mem_singleton.1 hp
      exact ⟨3, 3072 * m + 48 * t, 48, rfl, _, List.mem_singleton_self _, rfl, Nat.le_refl _, Nat.le_refl _⟩
    rw [ite_eq_right h63, ← f0]
    refine hg.w hc3 (by decide) (by decide) fun p hp ↦ ?_
    obtain rfl := List.mem_singleton.1 hp
    exact ⟨show 3 < 4 by decide, show 3072 * m + 48 * t + 48 ≤ 73728 by omega, fun h ↦ absurd h (show (3 : Nat) ≠ 0 by decide)⟩
  · have h63 : t = 63 := by have := q2.symm.trans (condAt hL.conds (List.mem_cons_of_mem _ List.mem_cons_self)); simp at this; omega
    have h23 : m ≠ 23 := by have := q3.symm.trans (cond1 hL.conds); simp at this; omega
    exact last rfl h63 (by rw [ite_eq_right h23])
  · have h63 : t = 63 := by have := q2.symm.trans (condAt hL.conds (List.mem_cons_of_mem _ List.mem_cons_self)); simp at this; omega
    have h23 : m = 23 := by have := q3.symm.trans (cond1 hL.conds); simp at this; omega
    exact last rfl h63 (by rw [ite_eq_left h23])

/-- **The `64` products of a payload word** (`1814 → 1343`, `1863`). -/
theorem prd_loop (B : Body L S' C k d0) {wE : E} (Q : Ptr2 L S' C d0 fo wv wts nW task (toF wE)) {R : ℕ → Part} {m : Nat} (hm : m < 24) {s0 : MachineState}
    (w0 : WrdR L rb wv stp fo task s0.data) (r8 : reg s0.data .r8 = BitVec.ofNat 64 (m + 1)) (hC : ColAt L R m 3 s0.data.dmem) {s : ℕ → F192Unreduced} {P : MachineState → Prop}
    (cont : ∀ s1, At L S' k d0 (if m = 23 then 1863 else 1343) s1 → Kr [.rax, .rdx, .rsi, .rdi, .r9, .r10, .r11] s0.data s1.data → Chg L S' limPrd s0.data.dmem s1.data.dmem →
      L.w s1.data.dmem 0 0 = L.sums + BitVec.ofNat 64 (3072 * (m + 1) + 32) → SumsAt L ((List.range 64).foldl (sumStep wE R m) s) s1.data.dmem → Eventually C.tr P s1) :
    ∀ t, t < 64 → ∀ s1, At L S' k d0 1814 s1 → Kr [.rax, .rdx, .rsi, .rdi, .r9, .r10, .r11] s0.data s1.data → Chg L S' limPrd s0.data.dmem s1.data.dmem →
      reg s1.data .rax = L.F + BitVec.ofNat 64 (8672 + 8 * t) → reg s1.data .rdx = BitVec.ofNat 64 (48 * t) → L.w s1.data.dmem 0 0 = L.sums + BitVec.ofNat 64 (3072 * m + 32) →
      SumsAt L ((List.range t).foldl (sumStep wE R m) s) s1.data.dmem → Eventually C.tr P s1 := by
  intro t ht s1 h1 kr hc rax rdx f0 hs
  have hC1 : ColAt L R m 3 s1.data.dmem := fun j hj u hu ↦ (B.geo.w hc (by decide) (show 7648 + 512 * j + 8 * u + 8 ≤ 10752 by omega) fun p hp ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨by decide, by decide, fun _ ↦ .inl (show 8 ≤ 7648 + 512 * j + 8 * u by omega)⟩
    · exact ⟨by decide, by decide, fun h ↦ absurd h (show (3 : Nat) ≠ 0 by decide)⟩).trans (hC j hj u hu)
  refine prd_step B Q hm ht h1 (w0.keep kr rfl) rax rdx ((kr .r8 (by decide) rfl).trans r8) f0 hC1 hs fun s2 h2 k2 e1 e2 c2 f2 hs2 ↦ ?_
  have kr2 : Kr [.rax, .rdx, .rsi, .rdi, .r9, .r10, .r11] s0.data s2.data := fun g x y ↦ (k2 g x y).trans (kr g x y)
  have hs2' : SumsAt L ((List.range (t + 1)).foldl (sumStep wE R m) s) s2.data.dmem := by rw [List.range_succ, List.foldl_append]; exact hs2
  by_cases h63 : t = 63
  · subst h63
    exact cont s2 h2 kr2 (hc.join c2) f2 hs2'
  · rw [ite_eq_right h63] at h2 f2
    exact prd_loop B Q hm w0 r8 hC cont (t + 1) (by omega) s2 h2 kr2 (hc.join c2) e1 e2 f2 hs2'
termination_by t => 64 - t

/-! ## The payload words -/

theorem sumW_keep (B : Body L S' C k d0) {m : Nat} {d d' : DataMem} (h : Fw L (sumW L m) d) (hc : Chg L S' (frl flCol) d d') : Fw L (sumW L m) d' :=
  B.geo.fw (fl := flCol) (ol := []) h (by rw [List.append_nil]; exact hc) (by show avoids flCol [0, 24, 672] = true; decide) (by decide) fun _ h ↦ (nomatch h)

/-- **A payload word's columns** (`1343 → 1804`). -/
theorem wrd_cols (B : Body L S' C k d0) {R : ℕ → Part} {m : Nat} (hm : m < 24) {s0 : MachineState} (h0 : At L S' k d0 1343 s0) (w0 : WrdR L rb wv stp fo task s0.data)
    (r8 : reg s0.data .r8 = BitVec.ofNat 64 m) (fw : Fw L (sumW L m) s0.data.dmem) (hR : RowsAt L R 192 s0.data.dmem) {P : MachineState → Prop}
    (cont : ∀ s1, At L S' k d0 1804 s1 → WrdR L rb wv stp fo task s1.data → reg s1.data .r8 = BitVec.ofNat 64 (m + 1) → reg s1.data .rdi = BitVec.ofNat 64 m →
      Chg L S' (frl flCol) s0.data.dmem s1.data.dmem → ColAt L R m 3 s1.data.dmem → Eventually C.tr P s1) : Eventually C.tr P s0 := by
  have hT : frT.Ok L S' C d0 [] := ⟨fun _ h ↦ (nomatch h), rfl, List.pairwise_singleton _ _, fun _ _ _ h ↦ (nomatch h), by decide⟩
  refine frT.go B.geo B.cs B.code h0.live hT (by decide) h0.rsp (fun _ h ↦ (nomatch h)) (fun _ h ↦ (nomatch h)) (fun _ h ↦ (nomatch h)) (fun _ h ↦ (nomatch h)) (ret := 0) wWrd
    (fun lf hlf ↦ by obtain rfl := List.mem_singleton.1 hlf; trivial) h0.pc fun lf hlf s1 hL ↦ ?_
  obtain rfl := List.mem_singleton.1 hlf
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := wrd_regs
  have e8 : Ev (frT.env L [] s0.data 0) (.reg .r8) m := r8
  have hc : Chg L S' [] s0.data.dmem s1.data.dmem := hL.same g2
  have w1 := w0.keep (hL.kr g1) rfl
  have e1 : reg s1.data .rdx = L.rows + BitVec.ofNat 64 (8 * m) := (hL.reg g3).trans ((Ev.ptr (env := frT.env L [] s0.data 0) ((env_fr 672).trans (fw (672, L.rows) (by simp [sumW]))) (e8.mul 8)).trans
    (by rw [Nat.mul_comm m 8]))
  refine col_loop B hm w1 e1 (hR.keep (Nat.le_refl _) B.geo hc fun _ h ↦ (nomatch h)) (fun s2 h2 k2 c2 C2 ↦ ?_) 0 (by decide) s1 (hL.at' rfl g1 h0.df h0.live hc limNil_ok)
    (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (hL.reg g4) (hL.reg g7) fun _ h ↦ absurd h (Nat.not_lt_zero _)
  exact cont s2 h2 (w1.keep k2 rfl) ((k2 .r8 (by decide) rfl).trans ((hL.reg g6).trans (e8.add (.lit 1)))) ((k2 .rdi (by decide) rfl).trans ((hL.reg g5).trans e8)) (hc.nil.join c2) C2

/-- **The sums' bounds** (`1804 → 1814`). -/
theorem chk_step (B : Body L S' C k d0) {m : Nat} (hm : m < 24) {s0 : MachineState} (h0 : At L S' k d0 1804 s0) (w0 : WrdR L rb wv stp fo task s0.data)
    (rdi : reg s0.data .rdi = BitVec.ofNat 64 m) (f24 : L.w s0.data.dmem 0 24 = 1536#64) {P : MachineState → Prop}
    (cont : ∀ s1, At L S' k d0 1814 s1 → Kr [.rax, .rdx, .rdi] s0.data s1.data → reg s1.data .rax = L.F + BitVec.ofNat 64 8672 → reg s1.data .rdx = BitVec.ofNat 64 0 →
      Chg L S' [] s0.data.dmem s1.data.dmem → Eventually C.tr P s1) : Eventually C.tr P s0 := by
  refine B.sm wChk (fun lf hlf ↦ ?_) h0 fun lf hlf s1 hL ↦ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  have e24 : Ev (smT.env L [] s0.data 0) (.load 0 24 8) 1536 := (env_fr 24).trans f24
  have edi : Ev (smT.env L [] s0.data 0) (.bin .shl .W64 (.reg .rdi) (.lit 6)) (m * 2 ^ 6) := Ev.shl (Ev.reg (r := .rdi) rdi) (by decide)
  have q1 := e24.ult edi (by decide) (by omega)
  have es := e24.sub edi (by omega) (by decide)
  have q2 := eval_or (es.ult (.lit 63) (by omega) (by decide)) (es.eq (.lit 63) (by omega) (by decide))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl
  · have := q1.symm.trans (cond1 hL.conds)
    simp at this; omega
  · have := q2.symm.trans (cond1 hL.conds)
    simp at this; omega
  · obtain ⟨g1, g2, g3, g4⟩ := chk_regs
    have hc : Chg L S' [] s0.data.dmem s1.data.dmem := hL.same g2
    exact cont s1 (hL.at' rfl g1 h0.df h0.live hc limNil_ok) (hL.kr g1) ((hL.reg g3).trans w0.r14) (hL.reg g4) hc

omit [Host] in
/-- The words' loop's change, of its parts. -/
theorem limSums_of1 {d d' : DataMem} (h : Chg L S' (frl flCol) d d') : Chg L S' limSums d d' :=
  h.mono fun p hp ↦ ⟨p, List.mem_cons_of_mem _ (List.mem_append_left _ hp), rfl, Nat.le_refl _, Nat.le_refl _⟩

omit [Host] in
theorem limSums_of2 {d d' : DataMem} (h : Chg L S' limPrd d d') : Chg L S' limSums d d' :=
  h.mono fun p hp ↦ ⟨p, by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> decide, rfl, Nat.le_refl _, Nat.le_refl _⟩

/-- **The payload words** (`1343 → 1863`). -/
theorem wrd_loop (B : Body L S' C k d0) {wE : E} (Q : Ptr2 L S' C d0 fo wv wts nW task (toF wE)) {R : ℕ → Part} {d1 : DataMem} (hR : RowsAt L R 192 d1)
    {s : ℕ → F192Unreduced} {P : MachineState → Prop}
    (cont : ∀ s1, At L S' k d0 1863 s1 → WrdR L rb wv stp fo task s1.data → Chg L S' limSums d1 s1.data.dmem → SumsAt L (sumsLoop s wE R) s1.data.dmem → Eventually C.tr P s1) :
    ∀ m, m < 24 → ∀ s1, At L S' k d0 1343 s1 → WrdR L rb wv stp fo task s1.data → reg s1.data .r8 = BitVec.ofNat 64 m → Chg L S' limSums d1 s1.data.dmem → Fw L (sumW L m) s1.data.dmem →
      SumsAt L ((List.range m).foldl (fun s m ↦ (List.range 64).foldl (sumStep wE R m) s) s) s1.data.dmem → Eventually C.tr P s1 := by
  intro m hm s1 h1 w1 r8 hc fw hs
  have hg := B.geo
  refine wrd_cols B hm h1 w1 r8 fw (hR.keep (Nat.le_refl _) hg hc (by decide)) fun s2 h2 w2 e8 edi c2 C2 ↦ ?_
  have fw2 := sumW_keep B fw c2
  refine chk_step B hm h2 w2 edi (fw2 (24, 1536#64) (by simp [sumW])) fun s3 h3 k3 eax edx c3 ↦ ?_
  have fw3 := sumW_keep B fw2 c3.nil
  have hs3 : SumsAt L ((List.range m).foldl (fun s m ↦ (List.range 64).foldl (sumStep wE R m) s) s) s3.data.dmem := fun n hn j hj ↦
    (hg.w (c2.join c3.nil) (by decide) (show 48 * n + 8 * j + 8 ≤ 73728 by omega) fun p hp ↦ by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact ⟨show 0 < 4 by decide, (by decide : ∀ q ∈ flCol, q.2 ≤ frB) q hq, fun h ↦ absurd h (show (0 : Nat) ≠ 3 by decide)⟩).trans (hs n hn j hj)
  have C3 : ColAt L R m 3 s3.data.dmem := fun j hj t ht ↦ (hg.w c3 (by decide) (show 7648 + 512 * j + 8 * t + 8 ≤ 10752 by omega) fun _ h ↦ (nomatch h)).trans (C2 j hj t ht)
  have w3 := w2.keep k3 rfl
  refine prd_loop B Q hm w3 ((k3 .r8 (by decide) rfl).trans e8) C3 (fun s4 h4 k4 c4 f4 hs4 ↦ ?_) 0 (by decide) s3 h3 (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) eax edx
    (fw3 (0, _) (List.mem_cons_self)) hs3
  have hc4 : Chg L S' limSums d1 s4.data.dmem := ((hc.join (limSums_of1 c2)).join c3.nil).join (limSums_of2 c4)
  have hs4' : SumsAt L ((List.range (m + 1)).foldl (fun s m ↦ (List.range 64).foldl (sumStep wE R m) s) s) s4.data.dmem := by
    rw [List.range_succ (n := m), List.foldl_append]; exact hs4
  by_cases h23 : m = 23
  · subst h23
    exact cont s4 h4 (w3.keep k4 rfl) hc4 hs4'
  · rw [ite_eq_right h23] at h4
    have fr : ∀ o, 8 ≤ o → o + 8 ≤ 10752 → L.w s4.data.dmem 0 o = L.w s3.data.dmem 0 o := fun o h1 h2 ↦ hg.w c4 (by decide) h2 fun p hp ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨by decide, by decide, fun _ ↦ .inl h1⟩
      · exact ⟨by decide, by decide, fun h ↦ absurd h (show (3 : Nat) ≠ 0 by decide)⟩
    refine wrd_loop B Q hR cont (m + 1) (by omega) s4 h4 (w3.keep k4 rfl) (((k4 .r8 (by decide) rfl).trans (k3 .r8 (by decide) rfl)).trans e8) hc4 (fun p hp ↦ ?_) hs4'
    simp only [sumW, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact f4
    · exact (fr 24 (by decide) (by decide)).trans (fw3 (24, 1536#64) (by simp [sumW]))
    · exact (fr 672 (by decide) (by decide)).trans (fw3 (672, L.rows) (by simp [sumW]))
termination_by m => 24 - m

/-- The frame's words at the rows' end. -/
@[expose] def sumW0 (L : Lay) (stp : BitVec 64) (task : Nat) : List (Nat × BitVec 64) :=
  [(0, L.sums), (24, 1536#64), (296, stp), (312, BitVec.ofNat 64 task), (672, L.rows)]

/-- **The sums of a task** (`1327 → 1863`). -/
theorem sums_stage (B : Body L S' C k d0) {wE : E} (Q : Ptr2 L S' C d0 fo wv wts nW task (toF wE)) {R : ℕ → Part} {s0 : MachineState} (h0 : At L S' k d0 1327 s0)
    (r13 : reg s0.data .r13 = fo) (rbp : reg s0.data .rbp = rb) (rbx : reg s0.data .rbx = 1#64) (fw : Fw L (sumW0 L stp task) s0.data.dmem)
    (hR : RowsAt L R 192 s0.data.dmem) {s : ℕ → F192Unreduced} (hs : SumsAt L s s0.data.dmem) {P : MachineState → Prop}
    (cont : ∀ s1, At L S' k d0 1863 s1 → WrdR L rb wv stp fo task s1.data → Chg L S' limSums s0.data.dmem s1.data.dmem → SumsAt L (sumsLoop s wE R) s1.data.dmem → Eventually C.tr P s1) :
    Eventually C.tr P s0 := by
  have hg := B.geo
  have hT : frT.Ok L S' C d0 [] := ⟨fun _ h ↦ (nomatch h), rfl, List.pairwise_singleton _ _, fun _ _ _ h ↦ (nomatch h), by decide⟩
  refine frT.go hg B.cs B.code h0.live hT (by decide) h0.rsp (fun _ h ↦ (nomatch h)) (fun _ h ↦ (nomatch h)) (fun _ h ↦ (nomatch h)) (fun _ h ↦ (nomatch h)) (ret := 0) wMs
    (fun lf hlf ↦ by obtain rfl := List.mem_singleton.1 hlf; trivial) h0.pc fun lf hlf s1 hL ↦ ?_
  obtain rfl := List.mem_singleton.1 hlf
  obtain ⟨g1, g2, g3, g4, g5⟩ := ms_regs
  have c1 : Chg L S' [] s0.data.dmem s1.data.dmem := hL.same g2
  have k1 := hL.kr g1
  refine B.memset wSet2 call_ok.2.2 (hL.at' rfl g1 h0.df h0.live c1 limNil_ok) ((hL.reg g3).trans (by
    show (frT.env L [] s0.data 0).base 0 + _ = _
    rw [env_rsp]; rfl)) (hL.reg g4) (hL.reg g5) (by decide) (by decide) fun s2 h2 k2 c2 _ ↦ ?_
  have c02 : Chg L S' (frl flCol) s0.data.dmem s2.data.dmem := c1.nil.join (c2.mono fun p hp ↦ by
    obtain rfl := List.mem_singleton.1 hp
    exact ⟨(0, 7648, 9184), by decide, rfl, Nat.le_refl _, Nat.le_refl _⟩)
  have fw2 : Fw L (sumW0 L stp task) s2.data.dmem := hg.fw (fl := flCol) (ol := []) fw (by rw [List.append_nil]; exact c02) (by show avoids flCol [0, 24, 296, 312, 672] = true; decide)
    (by decide) fun _ h ↦ (nomatch h)
  have e13 : reg s2.data .r13 = fo := ((k2 _ rfl).trans (k1 .r13 (by decide) rfl)).trans r13
  let rs : List Rk := [.fx fo 24]
  have hTc : colT.Ok L S' C d0 rs := by
    refine ⟨fun q hq ↦ ?_, rfl, ?_, fun i a n h ↦ ?_, by decide⟩
    · obtain rfl := List.mem_singleton.1 hq
      exact Q.rFo
    · simp [rs, Rk.Off]
    · rcases i with _ | i <;> simp [rs, colT] at h ⊢
  have ebx : Ev (colT.env L rs s2.data 0) (.reg .rbx) 1 := ((k2 _ rfl).trans (k1 .rbx (by decide) rfl)).trans rbx
  refine colT.go hg B.cs B.code h2.live hTc (by decide) h2.rsp (fun _ h ↦ (nomatch h)) (fun q hq ↦ ?_) (fun _ h ↦ (nomatch h)) (fun _ h ↦ (nomatch h)) (ret := 0) wCol (fun lf hlf ↦ ?_) h2.pc
    fun lf hlf s3 hL3 ↦ ?_
  · obtain rfl := List.mem_singleton.1 hq
    rw [env_base (x := .fx fo 24) rfl]
    exact e13.trans (BitVec.add_zero _).symm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl <;> trivial
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl
  · exact absurd ((ebx.and_self.eq (.lit 0) (by decide) (by decide)).symm.trans (cond1 hL3.conds)) (by decide)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := col_regs
  have k3 := hL3.kr a1
  have c3 : Chg L S' [(0, 0, 8)] s2.data.dmem s3.data.dmem := hL3.chg a8 fun p hp ↦ by
    obtain rfl := List.mem_singleton.1 hp
    exact ⟨0, 0, frB, rfl, _, List.mem_singleton_self _, rfl, by decide, by decide⟩
  have c03 : Chg L S' limSums s0.data.dmem s3.data.dmem := (limSums_of1 c02).join (c3.mono fun p hp ↦ by
    obtain rfl := List.mem_singleton.1 hp
    exact ⟨(0, 0, 8), by decide, rfl, Nat.le_refl _, Nat.le_refl _⟩)
  have vp : ∀ o : Nat, (Sym.ptr 0 (o : Int)).eval (colT.env L rs s2.data 0) = L.F + BitVec.ofNat 64 o := fun o ↦ by
    show (colT.env L rs s2.data 0).base 0 + BitVec.ofInt 64 (o : Int) = _
    rw [env_rsp, BitVec.ofInt_natCast]
  refine wrd_loop B Q hR cont 0 (by decide) s3 (hL3.at' rfl a1 h2.df h2.live c3 fun p hp ↦ by obtain rfl := List.mem_singleton.1 hp; exact ⟨by decide, by decide⟩)
    ⟨((k3 .rbp (by decide) rfl).trans ((k2 _ rfl).trans (k1 .rbp (by decide) rfl))).trans rbp, (hL3.reg a2).trans ((env_fr 312).trans (fw2 (312, BitVec.ofNat 64 task) (by simp [sumW0]))),
      (hL3.reg a3).trans (Q.rFo.ld rfl h2.live (by decide) Q.wvP), (k3 .r13 (by decide) rfl).trans e13, (hL3.reg a5).trans ((env_fr 296).trans (fw2 (296, stp) (by simp [sumW0]))), (hL3.reg a6).trans (vp 8672),
      (hL3.reg a7).trans (vp 1536)⟩ (hL3.reg a4) c03 (fun p hp ↦ ?_) fun n hn j hj ↦ ?_
  · have fr : ∀ o, 8 ≤ o → o + 8 ≤ 10752 → L.w s3.data.dmem 0 o = L.w s2.data.dmem 0 o := fun o h1 h2 ↦ hg.w c3 (by decide) h2 fun p hp ↦ by
      obtain rfl := List.mem_singleton.1 hp
      exact ⟨by decide, by decide, fun _ ↦ .inl h1⟩
    simp only [sumW, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · show L.w s3.data.dmem 0 0 = _
      rw [hL3.fr (u := 0) (by decide), a9]
      show ext .W64 (low .W64 (BitVec.ofNat 64 32) + low .W64 ((Sym.load 0 0 8).eval _)) = _
      rw [low_W64, low_W64, ext_W64, env_fr, fw2 (0, L.sums) (by simp [sumW0]), BitVec.add_comm]
    · exact (fr 24 (by decide) (by decide)).trans (fw2 (24, 1536#64) (by simp [sumW0]))
    · exact (fr 672 (by decide) (by decide)).trans (fw2 (672, L.rows) (by simp [sumW0]))
  · refine ((hg.w c3 (by decide) (show 48 * n + 8 * j + 8 ≤ 73728 by omega) fun p hp ↦ ?_).trans (hg.w c02 (by decide) (show 48 * n + 8 * j + 8 ≤ 73728 by omega) fun p hp ↦ ?_)).trans (hs n hn j hj)
    · obtain rfl := List.mem_singleton.1 hp
      exact ⟨by decide, by decide, fun h ↦ absurd h (show (0 : Nat) ≠ 3 by decide)⟩
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact ⟨show 0 < 4 by decide, (by decide : ∀ q ∈ flCol, q.2 ≤ frB) q hq, fun h ↦ absurd h (show (0 : Nat) ≠ 3 by decide)⟩

end

end

end ProverX64V3Clmul.KeccakGkr.Layer.Buckets
