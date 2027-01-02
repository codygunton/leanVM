import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.SliceBuf
import ProverAsm.Heavy

/-!
# The virtual columns: their slices

`Sliced.virt`: from 4661 to 4831 the code puts the slices of the two groups of virtual columns, each column in a `Vec` of its own, at their places in the array.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove.Cut ProverX64V3Clmul.Shim.ProveJoin.BusTables ProverX64V3Clmul.Shim.ProveJoin.Rows
open ProverAsm.Bus.X64.BodyKit hiding FrSame After FrSame.trans FrSame.mono callee_step rt_step pure_step malloc_step free_step
open ProverAsm.Statement.TranscriptTier (VecHdr)
open LeanVM.Protocol.Verifier (Placement)

set_option linter.unusedSectionVars false
set_option maxRecDepth 4000

/-- **A group of `n` virtual columns**: the `Vec` at `o1` of the frame has the headers of their `Vec`s in the block `po`; column `j` is at `bf j` with `ln j` words. -/
structure VirtAt (m0 : MachineData) (own0 : List (BitVec 64 × Nat)) (d0 : DataMem) (o1 n : Nat) (po : BitVec 64) (bf : Nat → BitVec 64) (ln : Nat → Nat) : Prop where
  ws : WordAt d0 (fr m0 (o1 + 8)) 8 po.toNat ∧ WordAt d0 (fr m0 (o1 + 16)) 8 n
  block : ∃ z, (po, z) ∈ own0 ∧ 24 * n ≤ z
  entry : ∀ j < n, WordAt d0 (po + BitVec.ofNat 64 (24 * j + 8)) 8 (bf j).toNat ∧ WordAt d0 (po + BitVec.ofNat 64 (24 * j + 16)) 8 (ln j)

/-- The slices with those of a group from column `o` on. -/
def withV (V : Nat → BitVec 64 × Nat) (o n : Nat) (bf : Nat → BitVec 64) (ln : Nat → Nat) (j : Nat) : BitVec 64 × Nat := if o ≤ j ∧ j < o + n then (bf (j - o), ln (j - o)) else V j

/-- The words of the headers, in order. -/
def headV (bf : Nat → BitVec 64) (ln : Nat → Nat) (j : Nat) : BitVec 64 := if j % 2 = 0 then bf (j / 2) else BitVec.ofNat 64 (ln (j / 2))

abbrev virtVs (pg sl po : BitVec 64) (bf : Nat → BitVec 64) (ln : Nat → Nat) (n : Nat) : List (BitVec 64) :=
  pg :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: sl :: po :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: 0 :: (List.range (2 * n)).map (headV bf ln)

theorem virt_ghost [Kraken.Labels] (m0 : MachineData) {pg sl po : BitVec 64} {bf : Nat → BitVec 64} {ln : Nat → Nat} {n j : Nat} (h : j < 2 * n) : BusTables.ghosts m0 (virtVs pg sl po bf ln n) (60 + j) = headV bf ln j := by
  unfold BusTables.ghosts
  rw [ite_eq_right (by omega), show 60 + j - 18 = j + 42 by omega]
  show ((List.range (2 * n)).map (headV bf ln)).getD j 0 = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

theorem vecW_mem : ∀ {n r g : Nat} {w : Write}, w ∈ vecW r g n → ∃ j < n, w = ⟨r, 24 * j + 8, 8, .var (g + 2 * j)⟩ ∨ w = ⟨r, 24 * j + 16, 8, .var (g + 2 * j + 1)⟩
  | 0, _, _, _, h => absurd h List.not_mem_nil
  | n + 1, r, g, w, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨n, by omega, .inl rfl⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨n, by omega, .inr rfl⟩
      · obtain ⟨j, hj, e⟩ := vecW_mem h
        exact ⟨j, by omega, e⟩

/-- Two halves of a word are the word. -/
theorem dw_apply (x : BitVec 64) : BinOp.or.apply .W64 (UnOp.trunc.apply .W32 x) (BinOp.shl.apply .W64 (BinOp.shr.apply .W64 x 32#64) 32#64) = x := by
  show BitVec.setWidth 64 (BitVec.setWidth 64 (BitVec.setWidth 64 (BitVec.setWidth 32 x)) ||| BitVec.setWidth 64 (BitVec.setWidth 64 (BitVec.setWidth 64 (BitVec.setWidth 64 ((BitVec.setWidth 64 x).ushiftRight 32)) <<< 32))) = x
  simp only [BitVec.ushiftRight_eq, BitVec.setWidth_eq]
  refine BitVec.eq_of_getLsbD_eq fun i hi ↦ ?_
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  by_cases h : i < 32
  · simp [h, hi]
  · simp [h, hi, show 32 + (i - 32) = i by omega]

theorem dw_eval [Kraken.Labels] {E : Env} (v : Sym) : (dw v).eval E = v.eval E := dw_apply _

theorem merge_low (x : BitVec 64) : low .W8 (BinOp.merge.apply .W8 x 61#64) = 61#8 := by
  simp only [BinOp.apply, low, BitVec.replaceLow]
  bv_decide

theorem bzhi_61 {x y : BitVec 64} (h : low .W8 y = 61#8) : BinOp.bzhi.apply .W64 x y = BitVec.ofNat 64 (x.toNat % 2 ^ 61) := by
  show BitVec.setWidth 64 (BitVec.setWidth 64 (BitVec.setWidth (low .W8 y).toNat (BitVec.setWidth 64 x))) = _
  rw [h, show (61#8 : BitVec 8).toNat = 61 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have := x.isLt
  omega

section
variable [Host] {pg sl sp q0 q1 q2 po : BitVec 64} {V : Nat → BitVec 64 × Nat} {bf : Nat → BitVec 64} {ln : Nat → Nat} {rt : Runtime} {S Sr : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own own'' own0 Xs Xs' Ys : List (BitVec 64 × Nat)} {d0 : DataMem} {k tc f f' : Nat} {s0 st st' : MachineState} {R : MachineState → Prop} {ws ws' : List (Nat × Nat)}

local notation "Now" => Nw rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0
local notation "Sd" => Sliced rt S σ T pool wp tb cell sc blocks W m0 lines' own0 d0 s0

variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

/-- A walk that writes nothing keeps the array. -/
theorem Sliced.walk (M : Sd V sl sp q0 q1 q2 σ' own st) {rs : List (BitVec 64 × Nat)} {E : Env} {e : Exp} (G : Got S m0 rs E k e st.data.dmem s0 st') (hk : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st'.data) (hl : e.lim = []) : Sd V sl sp q0 q1 q2 σ' own st' := by
  have hf : FrSame m0 [] st.data.dmem st'.data.dmem := by have := G.frame; rwa [hl] at this
  obtain ⟨N1, O1⟩ := M.made.now.walk H G hk (by rw [hl]; rfl) (by rw [hl]; rfl)
  exact ⟨M.made.keep H [] N1 (fun _ h ↦ h) O1 hf (fun _ h ↦ h) rfl, M.spans.keep fun x hx ↦ O1 (sp, 96) (by simp) _ (inRange_lt' (by simp only; omega)), M.slices.keep fun x hx ↦ O1 (sl, 3360) (by simp) _ (inRange_lt' (by simp only; omega))⟩

/-- The regions of a group: the array and the headers. -/
theorem virt_regions {o1 n : Nat} (D : VirtAt m0 own0 d0 o1 n po bf ln) (h0 : 0 < n) (M : Sd V sl sp q0 q1 q2 σ' own st) :
    (∀ r ∈ [(sl, 3360), (po, 24 * n)], Seen S m0 st.data.dmem r) ∧ [(sl, 3360), (po, 24 * n)].Pairwise (fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) ∧ (sl, 3360) ∈ own := by
  have N := M.made.now
  obtain ⟨z, hz, hz2⟩ := D.block
  have ms : (sl, 3360) ∈ own := N.mem _ (by simp)
  have mp : (po, z) ∈ own := N.mem _ (List.mem_append_right _ hz)
  have s1 := own_seen H N.kept ms
  obtain ⟨s2, -⟩ := part_seen H N.kept (n := 24 * n) mp hz2 (by omega)
  refine ⟨fun r hr ↦ ?_, List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩, ms⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact s1
    · rw [List.mem_singleton.mp hr]; exact s2
  · rw [List.mem_singleton.mp hr]
    exact parts_apart N.kept ms mp (fun e ↦ (List.nodup_append.mp N.nd).2.2 _ List.mem_cons_self _ hz e) s1 s2 (fun _ h ↦ h) fun x hx ↦ Nat.lt_of_lt_of_le hx hz2

/-- The words of the headers, as a template has them. -/
theorem virt_words {o1 n : Nat} (D : VirtAt m0 own0 d0 o1 n po bf ln) (M : Sd V sl sp q0 q1 q2 σ' own st) {E : Env} (hv : ∀ j, E.vars j = BusTables.ghosts m0 (virtVs pg sl po bf ln n) j) (hb : E.base 2 = po) :
    AllOf (fun w ↦ WordAt st.data.dmem (place m0 E w) w.n (w.v.eval E).toNat) (BusTables.fw 144 (BusInputs.L 210) :: vecW 2 60 n) := by
  obtain ⟨z, hz, hz2⟩ := D.block
  refine ⟨word_ofNat (M.made.ws (144, 210) (by simp)), allOf_of_forall fun w hw ↦ ?_⟩
  obtain ⟨j, hj, rfl | rfl⟩ := vecW_mem hw
  · show WordAt st.data.dmem (E.base 2 + BitVec.ofNat 64 (24 * j + 8)) 8 (E.vars (60 + 2 * j)).toNat
    rw [hb, hv, virt_ghost m0 (by omega), headV, ite_eq_left (by omega), show 2 * j / 2 = j by omega]
    exact M.made.now.same0 H hz (by simp only; omega) (D.entry j hj).1
  · show WordAt st.data.dmem (E.base 2 + BitVec.ofNat 64 (24 * j + 16)) 8 (E.vars (60 + (2 * j + 1))).toNat
    rw [hb, hv, virt_ghost m0 (by omega), headV, ite_eq_right (by omega), show (2 * j + 1) / 2 = j by omega]
    exact word_ofNat (M.made.now.same0 H hz (by simp only; omega) (D.entry j hj).2)

/-- **After a copy of the headers**: the group's slices. -/
theorem virt_next {o n kk : Nat} (ho : o + n ≤ 210) (HLN : ∀ j < n, ln j < 2 ^ 64) (M : Sd V sl sp q0 q1 q2 σ' own st) {po : BitVec 64} {E : Env} {c : List (SBool × Bool)} {rs : List (Reg64 × Sym)} {i' : Nat} (hv : ∀ j, E.vars j = BusTables.ghosts m0 (virtVs pg sl po bf ln n) j) (hb : E.base 1 = sl)
    (G : Got S m0 [(sl, 3360), (po, 24 * n)] E k (here i' c rs (sliW o n kk) [] [] [(1, 16 * o, 16 * (o + n))]) st.data.dmem s0 st') (hk : KeptAt rt S σ T pool wp tb cell sc 2936 blocks W m0 σ' lines' own st'.data) : Sd (withV V o n bf ln) sl sp q0 q1 q2 σ' own st' := by
  have N := M.made.now
  obtain ⟨N1, o1, o2⟩ := N.write H (b := (sl, 3360)) (a := sl) (z := 3360) (lo := 16 * o) (hi := 16 * (o + n)) (u := 0) G hk (by simp) rfl (BitVec.add_zero _).symm (by simp only; omega)
    (by show (Nat.beq 1 0 || (Nat.beq 1 1 && Nat.ble (16 * o) (16 * o) && Nat.ble (16 * (o + n)) (16 * (o + n))) && true) = true; simp) rfl
  have hn := List.nodup_cons.mp N.nd
  have o3 : ∀ c ∈ (sp, 96) :: ownXs q0 q1 q2, ∀ x, InRange c.1 c.2 x → st'.data.dmem.get? x = st.data.dmem.get? x := fun c hc ↦ o1 c (List.mem_append_left _ (List.mem_cons_of_mem _ hc)) fun e ↦ hn.1 (List.mem_append_left _ (e ▸ hc))
  have new : ∀ j < 2 * n, WordAt st'.data.dmem (sl + BitVec.ofNat 64 (16 * o + 8 * j)) 8 (headV bf ln j).toNat := fun j hj ↦ by
    have hw := mem_of_allOf G.words (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
    have hw' : WordAt st'.data.dmem (E.base 1 + BitVec.ofNat 64 (16 * o + 8 * j)) 8 ((if j < kk then dw (.var (60 + j)) else .var (60 + j) : Sym).eval E).toNat := hw
    have e : (if j < kk then dw (.var (60 + j)) else .var (60 + j) : Sym).eval E = headV bf ln j := by
      split
      · rw [dw_eval]
        exact (hv _).trans (virt_ghost m0 hj)
      · exact (hv _).trans (virt_ghost m0 hj)
    rwa [e, hb] at hw'
  refine ⟨⟨N1, fun t ht ↦ ⟨(M.made.mine t ht).1, (M.made.mine t ht).2.keep (Nat.le_refl _) (o3 (t.1, 24 * t.2.2) ?_)⟩, M.made.ws.keep (L := []) (G.frame.mono rfl) rfl⟩, M.spans.keep fun x hx ↦ o3 (sp, 96) (by simp) _ (inRange_lt' (by simp only; omega)), fun j hj ↦ ?_⟩
  · simp only [ownOs, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> simp
  · by_cases hx : o ≤ j ∧ j < o + n
    · have h1 := new (2 * (j - o)) (by omega)
      have h2 := new (2 * (j - o) + 1) (by omega)
      rw [headV, ite_eq_left (by omega), show 2 * (j - o) / 2 = j - o by omega, show 16 * o + 8 * (2 * (j - o)) = 16 * j by omega] at h1
      rw [headV, ite_eq_right (by omega), show (2 * (j - o) + 1) / 2 = j - o by omega, show 16 * o + 8 * (2 * (j - o) + 1) = 16 * j + 8 by omega] at h2
      rw [withV, ite_eq_left hx]
      refine ⟨h1, ?_⟩
      have hl : ln (j - o) < 2 ^ 64 := HLN (j - o) (by omega)
      rwa [ofNat_lt hl] at h2
    · rw [withV, ite_eq_right hx]
      have ho : ∀ i < 16, st'.data.dmem.get? (sl + BitVec.ofNat 64 (16 * j + i)) = st.data.dmem.get? (sl + BitVec.ofNat 64 (16 * j + i)) := fun i hi ↦ o2 _ (by simp only; omega) (by omega)
      exact ⟨word_move (M.slices j hj).1 fun i hi ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact ho i (by omega), word_move (M.slices j hj).2 fun i hi ↦ by rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]; exact ho (8 + i) (by omega)⟩

set_option maxHeartbeats 1000000 in
/-- The first instructions of the group at 116: from 4661 to 4678. -/
theorem virt_out_a (hpl : Placed peCode k) (D : VirtAt m0 own0 d0 1848 36 po bf ln) (M : Sd V sl sp q0 q1 q2 σ' own st) (hpc : st.pc = Host.addrOf (k + 4661)) (wp0 : WordAt d0 (fr m0 224) 8 pg.toNat)
    (cont : ∀ st', Sd V sl sp q0 q1 q2 σ' own st' → st'.pc = Host.addrOf (k + 4678) → reg st'.data .r14 = pg → reg st'.data .r15 = fr m0 1264 → reg st'.data .r12 = sl → reg st'.data .rbx = 2305843009213693951#64 → reg st'.data .rax = po → reg st'.data .rcx = 108#64 → reg st'.data .r10 = 94#64 → reg st'.data .r8 = 2305843009213693987#64 → reg st'.data .rdx = 0#64 → reg st'.data .r9 = 35#64 → low .W8 (reg st'.data .r11) = 61#8 → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have N := M.made.now
  obtain ⟨hr, hp, ms⟩ := virt_regions H D (by omega) M
  have w1 := N.first_word H D.ws.1 rfl (by omega)
  have w2 := N.first_word H D.ws.2 rfl (by omega)
  refine go H hpl N.kept okOutA (virtVs pg sl po bf ln 36) 0 rfl rfl hpc hr hp (.inl rfl) N.reach trivial ⟨word_ofNat w2, N.first_word H (o := 224) wp0 rfl (by omega), (congrArg (fun v : BitVec 64 ↦ WordAt st.data.dmem (fr m0 120) 8 v.toNat) ((ptr_eval (p := sl) _ 1 0 rfl).trans (BitVec.add_zero _))).mpr (M.made.ws (120, sl.toNat) (by simp)), word_ofNat (M.made.ws (144, 210) (by simp)), (congrArg (fun v : BitVec 64 ↦ WordAt st.data.dmem (fr m0 1856) 8 v.toNat) ((ptr_eval (p := po) _ 2 0 rfl).trans (BitVec.add_zero _))).mpr w1, trivial⟩ rfl trivial trivial trivial ⟨trivial, trivial⟩ rfl ⟨fun st1 G k1 ↦ ?_, trivial⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, -⟩ := G.regs
  exact cont st1 (M.walk H G k1 rfl) G.pc g6 (g7.trans (fp_eval H rfl 1264)) (g5.trans ((ptr_eval (p := sl) _ 1 0 rfl).trans (BitVec.add_zero _))) g3 (g1.trans ((ptr_eval (p := po) _ 2 0 rfl).trans (BitVec.add_zero _))) g2 g4 g8 g9 (g10.trans ((bzhi_61 (merge_low _)).trans (by exact (by decide : BitVec.ofNat 64 ((BitVec.ofNat 64 2305843009213693987).toNat % 2 ^ 61) = 35#64)))) (by rw [show reg st1.data .r11 = _ from g11]; exact merge_low _)

/-- The group at 116: from 4678 to 4685. -/
theorem virt_out_b (hpl : Placed peCode k) (D : VirtAt m0 own0 d0 1848 36 po bf ln) (M : Sd V sl sp q0 q1 q2 σ' own st) (hpc : st.pc = Host.addrOf (k + 4678)) (r14 : reg st.data .r14 = pg) (r15 : reg st.data .r15 = fr m0 1264) (r12 : reg st.data .r12 = sl) (rbx : reg st.data .rbx = 2305843009213693951#64) (rax : reg st.data .rax = po) (rcx : reg st.data .rcx = 108#64) (r10 : reg st.data .r10 = 94#64) (r8 : reg st.data .r8 = 2305843009213693987#64) (rdx : reg st.data .rdx = 0#64) (r9 : reg st.data .r9 = 35#64) (r11 : low .W8 (reg st.data .r11) = 61#8)
    (cont : ∀ st', Sd V sl sp q0 q1 q2 σ' own st' → st'.pc = Host.addrOf (k + 4685) → reg st'.data .r14 = pg → reg st'.data .r15 = fr m0 1264 → reg st'.data .r12 = sl → reg st'.data .rbx = 2305843009213693951#64 → reg st'.data .rax = po → reg st'.data .rcx = 108#64 → reg st'.data .r10 = 94#64 → reg st'.data .rdx = 35#64 → reg st'.data .r9 = 35#64 → reg st'.data .rdi = sl + 1856#64 → reg st'.data .rsi = po → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have N := M.made.now
  obtain ⟨hr, hp, ms⟩ := virt_regions H D (by omega) M
  refine go H hpl N.kept okOutB (virtVs pg sl po bf ln 36) 0 rfl rfl hpc hr hp (.inl rfl) N.reach ⟨r9, r8, rdx, r14, r15.trans (fp_eval H rfl 1264).symm, r12.trans (by exact ((ptr_eval (p := sl) _ 1 0 rfl).trans (BitVec.add_zero _)).symm), rbx, rax.trans (by exact ((ptr_eval (p := po) _ 2 0 rfl).trans (BitVec.add_zero _)).symm), rcx, r10, trivial⟩
    (virt_words H D M (fun _ ↦ rfl) (Env.base_eq rfl)) rfl trivial trivial trivial ⟨trivial, trivial⟩ rfl ⟨fun st1 G k1 ↦ ?_, trivial⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, -⟩ := G.regs
  exact cont st1 (M.walk H G k1 rfl) G.pc g6 (g7.trans (fp_eval H rfl 1264)) (g5.trans ((ptr_eval (p := sl) _ 1 0 rfl).trans (BitVec.add_zero _))) g3 (g1.trans ((ptr_eval (p := po) _ 2 0 rfl).trans (BitVec.add_zero _))) g2 g4 (g9.trans ((bzhi_61 r11).trans (by exact (by decide : BitVec.ofNat 64 ((BitVec.ofNat 64 2305843009213693987).toNat % 2 ^ 61) = 35#64)))) g10 (g11.trans (by exact ptr_eval (p := sl) _ 1 1856 rfl)) (g12.trans ((ptr_eval (p := po) _ 2 0 rfl).trans (BitVec.add_zero _)))

/-- The group at 116: from 4685 to 4748, the copy. -/
theorem virt_out_c (hpl : Placed peCode k) (HLN : ∀ j < 36, ln j < 2 ^ 64) (D : VirtAt m0 own0 d0 1848 36 po bf ln) (M : Sd V sl sp q0 q1 q2 σ' own st) (hpc : st.pc = Host.addrOf (k + 4685)) (r14 : reg st.data .r14 = pg) (r15 : reg st.data .r15 = fr m0 1264) (r12 : reg st.data .r12 = sl) (rbx : reg st.data .rbx = 2305843009213693951#64) (rax : reg st.data .rax = po) (rcx : reg st.data .rcx = 108#64) (r10 : reg st.data .r10 = 94#64) (rdx : reg st.data .rdx = 35#64) (r9 : reg st.data .r9 = 35#64) (rdi : reg st.data .rdi = sl + 1856#64) (rsi : reg st.data .rsi = po)
    (cont : ∀ st', Sd (withV V 116 36 bf ln) sl sp q0 q1 q2 σ' own st' → st'.pc = Host.addrOf (k + 4748) → reg st'.data .r14 = pg → reg st'.data .r15 = fr m0 1264 → reg st'.data .r12 = sl → reg st'.data .rbx = 2305843009213693951#64 → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have N := M.made.now
  obtain ⟨hr, hp, ms⟩ := virt_regions H D (by omega) M
  refine go H hpl N.kept okOutC (virtVs pg sl po bf ln 36) 3360 (by decide +kernel) rfl hpc hr hp (.inr ⟨_, rfl, Nat.le_refl _, fun x hx ↦ ⟨_, ms, hx⟩⟩) N.reach ⟨r9, rdi.trans (by exact (ptr_eval (p := sl) _ 1 1856 rfl).symm), rsi.trans (by exact ((ptr_eval (p := po) _ 2 0 rfl).trans (BitVec.add_zero _)).symm), rdx, r14, r15.trans (fp_eval H rfl 1264).symm, r12.trans (by exact ((ptr_eval (p := sl) _ 1 0 rfl).trans (BitVec.add_zero _)).symm), rbx, rax.trans (by exact ((ptr_eval (p := po) _ 2 0 rfl).trans (BitVec.add_zero _)).symm), rcx, r10, trivial⟩
    (virt_words H D M (fun _ ↦ rfl) (Env.base_eq rfl)) rfl trivial trivial trivial ⟨trivial, trivial, trivial, trivial⟩ (by decide +kernel) ⟨fun st1 G k1 ↦ ?_, fun st1 G k1 ↦ ?_, fun st1 G k1 ↦ ?_, trivial⟩
  all_goals
    obtain ⟨g1, g2, g3, g4, -⟩ := G.regs
    exact cont st1 (virt_next H (by omega) HLN M (fun _ ↦ rfl) (Env.base_eq rfl) G k1) G.pc g2 (g3.trans (fp_eval H rfl 1264)) (g1.trans ((ptr_eval (p := sl) _ 1 0 rfl).trans (BitVec.add_zero _))) g4

theorem virt_out (hpl : Placed peCode k) (HLN : ∀ j < 36, ln j < 2 ^ 64) (D : VirtAt m0 own0 d0 1848 36 po bf ln) (M : Sd V sl sp q0 q1 q2 σ' own st) (hpc : st.pc = Host.addrOf (k + 4661)) (wp0 : WordAt d0 (fr m0 224) 8 pg.toNat)
    (cont : ∀ st', Sd (withV V 116 36 bf ln) sl sp q0 q1 q2 σ' own st' → st'.pc = Host.addrOf (k + 4748) → reg st'.data .r14 = pg → reg st'.data .r15 = fr m0 1264 → reg st'.data .r12 = sl → reg st'.data .rbx = 2305843009213693951#64 → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st :=
  virt_out_a H hpl D M hpc wp0 fun _ M1 p1 a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 ↦ virt_out_b H hpl D M1 p1 a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 fun _ M2 p2 a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 ↦ virt_out_c H hpl HLN D M2 p2 a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 cont

set_option maxHeartbeats 1000000 in
/-- The first instructions of the group at 152: from 4748 to 4761. -/
theorem virt_in_a (hpl : Placed peCode k) (D : VirtAt m0 own0 d0 1872 27 po bf ln) (M : Sd V sl sp q0 q1 q2 σ' own st) (hpc : st.pc = Host.addrOf (k + 4748)) (r14 : reg st.data .r14 = pg) (r15 : reg st.data .r15 = fr m0 1264) (r12 : reg st.data .r12 = sl) (rbx : reg st.data .rbx = 2305843009213693951#64)
    (cont : ∀ st', Sd V sl sp q0 q1 q2 σ' own st' → st'.pc = Host.addrOf (k + 4761) → reg st'.data .r14 = pg → reg st'.data .r15 = fr m0 1264 → reg st'.data .r12 = sl → reg st'.data .rbx = 2305843009213693951#64 → reg st'.data .rax = po → reg st'.data .rcx = 81#64 → reg st'.data .r10 = 58#64 → reg st'.data .r8 = 2305843009213693978#64 → reg st'.data .rdx = 0#64 → reg st'.data .r9 = 26#64 → low .W8 (reg st'.data .r11) = 61#8 → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have N := M.made.now
  obtain ⟨hr, hp, ms⟩ := virt_regions H D (by omega) M
  have w1 := N.first_word H D.ws.1 rfl (by omega)
  have w2 := N.first_word H D.ws.2 rfl (by omega)
  refine go H hpl N.kept okInA (virtVs pg sl po bf ln 27) 0 rfl rfl hpc hr hp (.inl rfl) N.reach ⟨r14, r15.trans (fp_eval H rfl 1264).symm, r12.trans (by exact ((ptr_eval (p := sl) _ 1 0 rfl).trans (BitVec.add_zero _)).symm), rbx, trivial⟩ ⟨word_ofNat w2, word_ofNat (M.made.ws (144, 210) (by simp)), (congrArg (fun v : BitVec 64 ↦ WordAt st.data.dmem (fr m0 1880) 8 v.toNat) ((ptr_eval (p := po) _ 2 0 rfl).trans (BitVec.add_zero _))).mpr w1, trivial⟩ rfl trivial trivial trivial ⟨trivial, trivial⟩ rfl ⟨fun st1 G k1 ↦ ?_, trivial⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, -⟩ := G.regs
  exact cont st1 (M.walk H G k1 rfl) G.pc g6 (g7.trans (fp_eval H rfl 1264)) (g5.trans ((ptr_eval (p := sl) _ 1 0 rfl).trans (BitVec.add_zero _))) g3 (g1.trans ((ptr_eval (p := po) _ 2 0 rfl).trans (BitVec.add_zero _))) g2 g4 g8 g9 (g10.trans ((bzhi_61 (merge_low _)).trans (by exact (by decide : BitVec.ofNat 64 ((BitVec.ofNat 64 2305843009213693978).toNat % 2 ^ 61) = 26#64)))) (by rw [show reg st1.data .r11 = _ from g11]; exact merge_low _)

/-- The group at 152: from 4761 to 4768. -/
theorem virt_in_b (hpl : Placed peCode k) (D : VirtAt m0 own0 d0 1872 27 po bf ln) (M : Sd V sl sp q0 q1 q2 σ' own st) (hpc : st.pc = Host.addrOf (k + 4761)) (r14 : reg st.data .r14 = pg) (r15 : reg st.data .r15 = fr m0 1264) (r12 : reg st.data .r12 = sl) (rbx : reg st.data .rbx = 2305843009213693951#64) (rax : reg st.data .rax = po) (rcx : reg st.data .rcx = 81#64) (r10 : reg st.data .r10 = 58#64) (r8 : reg st.data .r8 = 2305843009213693978#64) (rdx : reg st.data .rdx = 0#64) (r9 : reg st.data .r9 = 26#64) (r11 : low .W8 (reg st.data .r11) = 61#8)
    (cont : ∀ st', Sd V sl sp q0 q1 q2 σ' own st' → st'.pc = Host.addrOf (k + 4768) → reg st'.data .r14 = pg → reg st'.data .r15 = fr m0 1264 → reg st'.data .r12 = sl → reg st'.data .rbx = 2305843009213693951#64 → reg st'.data .rax = po → reg st'.data .rcx = 81#64 → reg st'.data .r10 = 58#64 → reg st'.data .rdx = 26#64 → reg st'.data .r9 = 26#64 → reg st'.data .rdi = sl + 2432#64 → reg st'.data .rsi = po → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have N := M.made.now
  obtain ⟨hr, hp, ms⟩ := virt_regions H D (by omega) M
  refine go H hpl N.kept okInB (virtVs pg sl po bf ln 27) 0 rfl rfl hpc hr hp (.inl rfl) N.reach ⟨r9, r8, rdx, r14, r15.trans (fp_eval H rfl 1264).symm, r12.trans (by exact ((ptr_eval (p := sl) _ 1 0 rfl).trans (BitVec.add_zero _)).symm), rbx, rax.trans (by exact ((ptr_eval (p := po) _ 2 0 rfl).trans (BitVec.add_zero _)).symm), rcx, r10, trivial⟩
    (virt_words H D M (fun _ ↦ rfl) (Env.base_eq rfl)) rfl trivial trivial trivial ⟨trivial, trivial⟩ rfl ⟨fun st1 G k1 ↦ ?_, trivial⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, -⟩ := G.regs
  exact cont st1 (M.walk H G k1 rfl) G.pc g6 (g7.trans (fp_eval H rfl 1264)) (g5.trans ((ptr_eval (p := sl) _ 1 0 rfl).trans (BitVec.add_zero _))) g3 (g1.trans ((ptr_eval (p := po) _ 2 0 rfl).trans (BitVec.add_zero _))) g2 g4 (g9.trans ((bzhi_61 r11).trans (by exact (by decide : BitVec.ofNat 64 ((BitVec.ofNat 64 2305843009213693978).toNat % 2 ^ 61) = 26#64)))) g10 (g11.trans (by exact ptr_eval (p := sl) _ 1 2432 rfl)) (g12.trans ((ptr_eval (p := po) _ 2 0 rfl).trans (BitVec.add_zero _)))

/-- The group at 152: from 4768 to 4831, the copy. -/
theorem virt_in_c (hpl : Placed peCode k) (HLN : ∀ j < 27, ln j < 2 ^ 64) (D : VirtAt m0 own0 d0 1872 27 po bf ln) (M : Sd V sl sp q0 q1 q2 σ' own st) (hpc : st.pc = Host.addrOf (k + 4768)) (r14 : reg st.data .r14 = pg) (r15 : reg st.data .r15 = fr m0 1264) (r12 : reg st.data .r12 = sl) (rbx : reg st.data .rbx = 2305843009213693951#64) (rax : reg st.data .rax = po) (rcx : reg st.data .rcx = 81#64) (r10 : reg st.data .r10 = 58#64) (rdx : reg st.data .rdx = 26#64) (r9 : reg st.data .r9 = 26#64) (rdi : reg st.data .rdi = sl + 2432#64) (rsi : reg st.data .rsi = po)
    (cont : ∀ st', Sd (withV V 152 27 bf ln) sl sp q0 q1 q2 σ' own st' → st'.pc = Host.addrOf (k + 4831) → reg st'.data .r14 = pg → reg st'.data .r15 = fr m0 1264 → reg st'.data .r12 = sl → reg st'.data .rbx = 2305843009213693951#64 → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have N := M.made.now
  obtain ⟨hr, hp, ms⟩ := virt_regions H D (by omega) M
  refine go H hpl N.kept okInC (virtVs pg sl po bf ln 27) 3360 (by decide +kernel) rfl hpc hr hp (.inr ⟨_, rfl, Nat.le_refl _, fun x hx ↦ ⟨_, ms, hx⟩⟩) N.reach ⟨r9, rdi.trans (by exact (ptr_eval (p := sl) _ 1 2432 rfl).symm), rsi.trans (by exact ((ptr_eval (p := po) _ 2 0 rfl).trans (BitVec.add_zero _)).symm), rdx, r14, r15.trans (fp_eval H rfl 1264).symm, r12.trans (by exact ((ptr_eval (p := sl) _ 1 0 rfl).trans (BitVec.add_zero _)).symm), rbx, rax.trans (by exact ((ptr_eval (p := po) _ 2 0 rfl).trans (BitVec.add_zero _)).symm), rcx, r10, trivial⟩
    (virt_words H D M (fun _ ↦ rfl) (Env.base_eq rfl)) rfl trivial trivial trivial ⟨trivial, trivial, trivial, trivial⟩ (by decide +kernel) ⟨fun st1 G k1 ↦ ?_, fun st1 G k1 ↦ ?_, fun st1 G k1 ↦ ?_, trivial⟩
  all_goals
    obtain ⟨g1, g2, g3, g4, -⟩ := G.regs
    exact cont st1 (virt_next H (by omega) HLN M (fun _ ↦ rfl) (Env.base_eq rfl) G k1) G.pc g2 (g3.trans (fp_eval H rfl 1264)) (g1.trans ((ptr_eval (p := sl) _ 1 0 rfl).trans (BitVec.add_zero _))) g4

theorem virt_in (hpl : Placed peCode k) (HLN : ∀ j < 27, ln j < 2 ^ 64) (D : VirtAt m0 own0 d0 1872 27 po bf ln) (M : Sd V sl sp q0 q1 q2 σ' own st) (hpc : st.pc = Host.addrOf (k + 4748)) (r14 : reg st.data .r14 = pg) (r15 : reg st.data .r15 = fr m0 1264) (r12 : reg st.data .r12 = sl) (rbx : reg st.data .rbx = 2305843009213693951#64)
    (cont : ∀ st', Sd (withV V 152 27 bf ln) sl sp q0 q1 q2 σ' own st' → st'.pc = Host.addrOf (k + 4831) → reg st'.data .r14 = pg → reg st'.data .r15 = fr m0 1264 → reg st'.data .r12 = sl → reg st'.data .rbx = 2305843009213693951#64 → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st :=
  virt_in_a H hpl D M hpc r14 r15 r12 rbx fun _ M1 p1 a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 ↦ virt_in_b H hpl D M1 p1 a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 fun _ M2 p2 a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 ↦ virt_in_c H hpl HLN D M2 p2 a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 cont

end

#guard_axioms virt_out
#guard_axioms virt_in

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
