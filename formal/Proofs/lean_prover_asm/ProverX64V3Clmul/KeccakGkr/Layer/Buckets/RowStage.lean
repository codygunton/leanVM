module

public import ProverX64V3Clmul.KeccakGkr.Layer.Buckets.Rows
import ProverAsm.Heavy

/-!
# The rows on the machine (x86-64)

`Groups::add_rows`, from the payloads' end (directive `493`) to the rows' end (`1327`).

- `dig_head`, `dig_sums`: a digit's pointers, and its nibble sums. `fold_step`: the two folds (`fold_sym`). `dig_loop`: the `24` digits.
- `rows_stage`: the rows' block then holds `rowsOf`'s rows.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.Buckets

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverX64V3Clmul.KeccakGkr.ProverPartClosure1
open ProverAsm.Runtime hiding Conf Placed
open ProverAsm.Runtime.X64 (Conf)
open ProverX64V3Clmul.KeccakGkr.Skip (wordAt)
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd
open ProverAsm.Model.KeccakGkr.Callees

@[expose] public section

/-- **The first `n` rows in memory.** -/
def RowsAt (L : Lay) (R : ℕ → Part) (n : Nat) (d : DataMem) : Prop := ∀ r < n, ∀ i < 24, L.w d 2 (192 * r + 8 * i) = BitVec.ofNat 64 (R r i)

/-- The frame's words that the digits' loop reads. -/
def digW (L : Lay) (fo oa sa : BitVec 64) : List (Nat × BitVec 64) :=
  [(8, fo), (248, oa), (256, 1#64), (264, 1#64), (272, sa), (280, L.rows), (288, 24#64), (672, L.rows)]

/-- The ranges of the frame that the digits' loop writes, and the rows. -/
def flDig : List (Nat × Nat) := (448, 456) :: (480, 488) :: (1280, 4352) :: (7648, 10720) :: flFold
def limDig : List (Nat × Nat × Nat) := frl flDig ++ [(2, 0, rowsBytes)]

/-- The registers at a digit's start. -/
structure DigH (L : Lay) (oa sa rb : BitVec 64) (dg : Nat) (m : MachineData) : Prop where
  rbp : reg m .rbp = rb
  r12 : reg m .r12 = L.pl
  r13 : reg m .r13 = L.pl
  r14 : reg m .r14 = BitVec.ofNat 64 1
  rbx : reg m .rbx = oa + BitVec.ofNat 64 (3200 * dg)
  rax : reg m .rax = BitVec.ofNat 64 dg
  rdx : reg m .rdx = sa
  rsi : reg m .rsi = L.rows

end

public section

theorem limDig_ok : LimOk limDig := by
  intro p hp
  simp only [limDig, frl, flDig, flFold, List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl <;> exact ⟨by decide, by decide⟩

section
variable [Host] {L : Lay} {S' k : Nat} {C : Conf} {d0 : DataMem} {oa sa rb fo : BitVec 64} {ord st : ℕ → ℕ → ℕ}

omit [Host] in
theorem digW_avoids : avoids flDig ((digW L fo oa sa).map Prod.fst) = true := by show avoids flDig [8, 248, 256, 264, 272, 280, 288, 672] = true; decide

/-- **A digit's pointers** (`530 → 545`). -/
theorem dig_head (B : Body L S' C k d0) {dg : Nat} {s0 : MachineState} (h0 : At L S' k d0 530 s0) (dh : DigH L oa sa rb dg s0.data) {P : MachineState → Prop}
    (cont : ∀ s1, At L S' k d0 545 s1 → DigR L oa sa rb dg s1.data → reg s1.data .rdi = L.F + BitVec.ofNat 64 1280 → reg s1.data .rsi = 0#64 →
      reg s1.data .rdx = BitVec.ofNat 64 3072 → Chg L S' [(0, 448, 456), (0, 480, 488)] s0.data.dmem s1.data.dmem →
      L.w s1.data.dmem 0 448 = L.rows + BitVec.ofNat 64 (1536 * dg) → L.w s1.data.dmem 0 480 = BitVec.ofNat 64 (dg + 1) → Eventually C.tr P s1) : Eventually C.tr P s0 := by
  have hT : digT.Ok L S' C d0 [] := ⟨fun _ h ↦ (nomatch h), rfl, List.pairwise_singleton _ _, fun _ _ _ h ↦ (nomatch h), by decide⟩
  refine digT.go B.geo B.cs B.code h0.live hT (by decide) h0.rsp (fun _ h ↦ (nomatch h)) (fun _ h ↦ (nomatch h)) (fun _ h ↦ (nomatch h)) (fun _ h ↦ (nomatch h)) (ret := 0) wDig
    (fun lf hlf ↦ by obtain rfl := List.mem_singleton.1 hlf; trivial) h0.pc fun lf hlf s1 hL ↦ ?_
  obtain rfl := List.mem_singleton.1 hlf
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := dig_regs
  have kr := hL.kr g1
  have rax : Ev (digT.env L [] s0.data 0) (.reg .rax) dg := dh.rax
  have hc : Chg L S' [(0, 448, 456), (0, 480, 488)] s0.data.dmem s1.data.dmem := hL.chg g8 fun p hp ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨0, 0, 4352, rfl, (0, 448, 456), by simp, rfl, by decide, by decide⟩
    · exact ⟨0, 0, 4352, rfl, (0, 480, 488), by simp, rfl, by decide, by decide⟩
  have hw : ∀ u, u + 8 ≤ 4352 → L.w s1.data.dmem 0 u = (loadSym wDig.S0.mem 0 u 8).eval (digT.env L [] s0.data 0) := fun u hu ↦ by
    have := hL.w (r := 0) (i := 0) (o := 0) (n := 4352) (u := u) rfl hu
    rwa [Nat.zero_add] at this
  refine cont s1 (hL.at' rfl g1 h0.df h0.live hc fun p hp ↦ ?_) ⟨(kr .rbp (by decide) rfl).trans dh.rbp, (kr .r12 (by decide) rfl).trans dh.r12, (kr .r13 (by decide) rfl).trans dh.r13,
    (kr .r14 (by decide) rfl).trans dh.r14, (kr .rbx (by decide) rfl).trans dh.rbx, ?_⟩ ?_ (hL.reg g3) (hL.reg g2) hc ?_ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact ⟨by decide, by decide⟩
  · refine (hL.reg g5).trans ((Ev.ptr (env := digT.env L [] s0.data 0) (a := .reg .rdx) dh.rdx ((rax.shl (m := 9) (by decide)).add (rax.mul 2))).trans ?_)
    rw [show dg * 2 ^ 9 + dg * 2 = 514 * dg by omega]
  · refine (hL.reg g4).trans ?_
    show (digT.env L [] s0.data 0).base 0 + _ = _
    rw [env_base (x := .pl 0 0 4352) rfl]
    exact congrArg (· + _) (BitVec.add_zero _)
  · rw [hw 448 (by decide), g6]
    refine (Ev.ptr (env := digT.env L [] s0.data 0) (a := .reg .rsi) dh.rsi ((rax.add (rax.mul 2)).shl (m := 9) (by decide))).trans ?_
    rw [show (dg + dg * 2) * 2 ^ 9 = 1536 * dg by omega]
  · rw [hw 480 (by decide), g7]
    exact rax.add (.lit 1)

/-- **A digit's nibble sums** (`530 → 630`). -/
theorem dig_sums (B : Body L S' C k d0) (G : Grp L S' C d0 oa sa ord st) {dg : Nat} (hd : dg < 24) {Pl : ℕ → Part} {s0 : MachineState} (h0 : At L S' k d0 530 s0)
    (dh : DigH L oa sa rb dg s0.data) (hP : PayAt L Pl s0.data.dmem) (hw : Fw L (digW L fo oa sa) s0.data.dmem) {P : MachineState → Prop}
    (cont : ∀ s1, At L S' k d0 630 s1 → DigR L oa sa rb dg s1.data → Chg L S' (frl flDig) s0.data.dmem s1.data.dmem →
      Fw L ((448, L.rows + BitVec.ofNat 64 (1536 * dg)) :: (480, BitVec.ofNat 64 (dg + 1)) :: digW L fo oa sa) s1.data.dmem →
      LowAt L (lowHighW Pl (ord dg) (st dg)).1 s1.data.dmem → HiAt L (lowHighW Pl (ord dg) (st dg)).2 16 s1.data.dmem → Eventually C.tr P s1) : Eventually C.tr P s0 := by
  have hg := B.geo
  refine dig_head B h0 dh fun s1 h1 d1 di si dx c1 w1 w2 ↦ ?_
  have hw1 : Fw L ((448, L.rows + BitVec.ofNat 64 (1536 * dg)) :: (480, BitVec.ofNat 64 (dg + 1)) :: digW L fo oa sa) s1.data.dmem :=
    .cons (.cons (hg.fw (fl := [(448, 456), (480, 488)]) (ol := []) hw c1 (by show avoids _ [8, 248, 256, 264, 272, 280, 288, 672] = true; decide) (by decide) fun _ h ↦ (nomatch h)) w2) w1
  refine B.memset wSet1 call_ok.2.1 h1 di si dx (by decide) (by decide) fun s2 h2 k2 c2 z2 ↦ ?_
  have hw2 := hg.fw (fl := [(1280, 4352)]) (ol := []) hw1 c2 (by show avoids _ [448, 480, 8, 248, 256, 264, 272, 280, 288, 672] = true; decide) (by decide) fun _ h ↦ (nomatch h)
  have d2 : DigR L oa sa rb dg s2.data := ⟨(k2 _ rfl).trans d1.rbp, (k2 _ rfl).trans d1.r12, (k2 _ rfl).trans d1.r13, (k2 _ rfl).trans d1.r14, (k2 _ rfl).trans d1.rbx, (k2 _ rfl).trans d1.r15⟩
  refine B.sm wLo0 (fun lf hlf ↦ by obtain rfl := List.mem_singleton.1 hlf; exact ⟨_, rfl⟩) h2 fun lf hlf s3 hL ↦ ?_
  obtain rfl := List.mem_singleton.1 hlf
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := lo0_regs
  have c3 : Chg L S' [] s2.data.dmem s3.data.dmem := hL.same g6
  have d3 : DigR L oa sa rb dg s3.data := d2.keep (hL.kr g1) rfl
  have c13 : Chg L S' (frl flDig) s0.data.dmem s3.data.dmem := ((c1.mono fun p hp ↦ ⟨p, ?_, rfl, Nat.le_refl _, Nat.le_refl _⟩).join (c2.mono fun p hp ↦ ⟨p, ?_, rfl, Nat.le_refl _, Nat.le_refl _⟩)).join c3.nil
  rotate_left
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> decide
  · obtain rfl := List.mem_singleton.1 hp; decide
  have hP3 : PayAt L Pl s3.data.dmem := hP.keep hg c13 (by decide)
  have lo3 : LowAt L (fun _ ↦ partZero) s3.data.dmem := fun j hj w hw ↦
    (hg.w c3 (by decide) (show 1280 + 192 * j + 8 * w + 8 ≤ 10752 by omega) fun _ h ↦ (nomatch h)).trans (z2 _ (by omega) (by omega))
  refine hi_loop B G hd d3 hP3 (fun s4 h4 k4 c4 lo4 hi4 ↦ ?_) 0 (by decide) s3 (hL.at' rfl g1 h2.df h2.live c3 limNil_ok) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (hL.reg g2)
    ((hL.reg g3).trans (d2.r15.trans (by rw [Nat.mul_zero, Nat.add_zero]))) (hL.reg g4) (hL.reg g5) (fun w hw ↦ by rw [hL.vat g7 rfl hw, g8 w hw]; rfl) lo3 fun _ h ↦ (nomatch h)
  exact cont s4 h4 (d3.keep k4 rfl) (c13.join (c4.mono fun p hp ↦ ⟨p, by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide, rfl,
    Nat.le_refl _, Nat.le_refl _⟩))
    (hg.fw (fl := [(1280, 4352), (7648, 10720)]) (ol := []) (hg.fw (fl := []) (ol := []) hw2 c3 (by show avoids _ [448, 480, 8, 248, 256, 264, 272, 280, 288, 672] = true; decide) (by decide)
      fun _ h ↦ (nomatch h)) c4 (by show avoids _ [448, 480, 8, 248, 256, 264, 272, 280, 288, 672] = true; decide) (by decide) fun _ h ↦ (nomatch h)) lo4 hi4

/-- **The folds** (`630 → 530`, `1327`): the digit's eight rows. -/
theorem fold_step (B : Body L S' C k d0) {dg : Nat} (hd : dg < 24) {Pl : ℕ → Part} {s0 : MachineState} (h0 : At L S' k d0 630 s0) (dr : DigR L oa sa rb dg s0.data)
    (hw : Fw L ((448, L.rows + BitVec.ofNat 64 (1536 * dg)) :: (480, BitVec.ofNat 64 (dg + 1)) :: digW L fo oa sa) s0.data.dmem)
    (hlo : LowAt L (lowHighW Pl (ord dg) (st dg)).1 s0.data.dmem) (hhi : HiAt L (lowHighW Pl (ord dg) (st dg)).2 16 s0.data.dmem) (hR : RowsAt L (rowsOf ord st Pl) (8 * dg) s0.data.dmem)
    {P : MachineState → Prop}
    (cont : ∀ s1, At L S' k d0 (if dg = 23 then 1327 else 530) s1 → (dg ≠ 23 → DigH L oa sa rb (dg + 1) s1.data) → (dg = 23 → reg s1.data .r13 = fo ∧ reg s1.data .rbp = rb ∧ reg s1.data .rbx = 1#64) →
      Chg L S' limDig s0.data.dmem s1.data.dmem → RowsAt L (rowsOf ord st Pl) (8 * (dg + 1)) s1.data.dmem → Eventually C.tr P s1) : Eventually C.tr P s0 := by
  have hg := B.geo
  let rs : List Rk := [.pl 2 (1536 * dg) 1536]
  have hT : foldT.Ok L S' C d0 rs := by
    refine ⟨fun q hq ↦ ?_, rfl, ?_, fun i a n h ↦ ?_, by decide⟩
    · obtain rfl := List.mem_singleton.1 hq
      exact ⟨by decide, by decide, show 1536 * dg + 1536 ≤ 36864 by omega⟩
    · simp [rs, Rk.Off]
    · rcases i with _ | i <;> simp [rs] at h ⊢
  have f0 : ∀ u, (Sym.load 0 u 8).eval (foldT.env L rs s0.data 0) = L.w s0.data.dmem 0 u := fun u ↦ by
    have := env_w (T := foldT) (L := L) (rs := rs) (ret := 0) (m := s0.data) (r := 0) (i := 0) (o := 0) (u := u) (n := frB) rfl
    rwa [Nat.zero_add] at this
  have hf : ∀ p ∈ ((448, L.rows + BitVec.ofNat 64 (1536 * dg)) :: (480, BitVec.ofNat 64 (dg + 1)) :: digW L fo oa sa), (Sym.load 0 p.1 8).eval (foldT.env L rs s0.data 0) = p.2 :=
    fun p hp ↦ (f0 _).trans (hw p hp)
  have f448 : (Sym.load 0 448 8).eval (foldT.env L rs s0.data 0) = L.rows + BitVec.ofNat 64 (1536 * dg) := hf (448, L.rows + BitVec.ofNat 64 (1536 * dg)) List.mem_cons_self
  have f480 : Ev (foldT.env L rs s0.data 0) (.load 0 480 8) (dg + 1) := hf (480, BitVec.ofNat 64 (dg + 1)) (List.mem_cons_of_mem _ List.mem_cons_self)
  refine foldT.go hg B.cs B.code h0.live hT (by decide) h0.rsp (fun _ h ↦ (nomatch h)) (fun q hq ↦ ?_) (fun _ h ↦ (nomatch h)) (fun _ h ↦ (nomatch h)) (ret := 0) wFold (fun lf hlf ↦ ?_) h0.pc
    fun lf hlf s1 hL ↦ ?_
  · obtain rfl := List.mem_singleton.1 hq
    rw [env_base (x := .pl 2 (1536 * dg) 1536) rfl]
    exact f448.trans (BitVec.add_zero _).symm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl | rfl <;> trivial
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := fold_regs
  have q1 := eval_not (Ev.eq (env := foldT.env L rs s0.data 0) (a := .load 0 480 8) (b := .load 0 288 8) (n := dg + 1) (m := 24) f480 (hf (288, 24#64) (by simp [digW]))
    (by omega) (by decide))
  have q2 := eval_not (Ev.eq (env := foldT.env L rs s0.data 0) (a := .load 0 264 8) (b := .reg .r14) (n := 1) (m := 1) (hf (264, 1#64) (by simp [digW])) dr.r14 (by decide) (by decide))
  have mem : lf.S ∈ [wFold.S0, wFold.S1] → Chg L S' limDig s0.data.dmem s1.data.dmem ∧ RowsAt L (rowsOf ord st Pl) (8 * (dg + 1)) s1.data.dmem := fun hS ↦ by
    have hs := fold_sym _ hS
    have hc' : Chg L S' (frl flFold ++ [(2, 1536 * dg, 1536 * dg + 1536)]) s0.data.dmem s1.data.dmem := hL.chg (g9 _ hS) fun p hp ↦ by
      rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
        have : q.2 ≤ frB := (by decide : ∀ q ∈ flFold, q.2 ≤ frB) q hq
        exact ⟨0, 0, frB, rfl, (0, q.1, q.2), List.mem_append_left _ (List.mem_map_of_mem hq), rfl, by show q.1 ≤ 0 + q.1; omega, by show 0 + q.2 ≤ q.2; omega⟩
      · obtain rfl := List.mem_singleton.1 hp
        exact ⟨2, 1536 * dg, 1536, rfl, _, List.mem_append_right _ (List.mem_singleton_self _), rfl, Nat.le_refl _, Nat.le_refl _⟩
    refine ⟨hc'.mono fun p hp ↦ ?_, fun r hr w hw ↦ ?_⟩
    · rcases List.mem_append.1 hp with hp | hp
      · exact ⟨p, List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)))), rfl, Nat.le_refl _, Nat.le_refl _⟩
      · obtain rfl := List.mem_singleton.1 hp
        exact ⟨(2, 0, rowsBytes), List.mem_append_right _ (List.mem_singleton_self _), rfl, Nat.zero_le _, show 1536 * dg + 1536 ≤ 36864 by omega⟩
    · have w1 : ∀ u, u + 8 ≤ 1536 → L.w s1.data.dmem 2 (1536 * dg + u) = (loadSym lf.S.mem 1 u 8).eval (foldT.env L rs s0.data 0) := fun u hu ↦
        hL.w (r := 1) (i := 2) (o := 1536 * dg) (n := 1536) rfl hu
      by_cases h8 : r < 8 * dg
      · rw [← hR r h8 w hw]
        refine hg.w hc' (by decide) (show 192 * r + 8 * w + 8 ≤ 36864 by omega) fun p hp ↦ ?_
        rcases List.mem_append.1 hp with hp | hp
        · obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
          exact ⟨show 0 < 4 by decide, (by decide : ∀ q ∈ flFold, q.2 ≤ frB) q hq, fun h ↦ absurd h (show (0 : Nat) ≠ 2 by decide)⟩
        · obtain rfl := List.mem_singleton.1 hp
          exact ⟨show 2 < 4 by decide, show 1536 * dg + 1536 ≤ 36864 by omega, fun _ ↦ .inr (show 192 * r + 8 * w + 8 ≤ 1536 * dg by omega)⟩
      · by_cases h4 : r - 8 * dg < 4
        · obtain ⟨i, rfl⟩ : ∃ i, r = 8 * dg + i := ⟨r - 8 * dg, by omega⟩
          have hi : i < 4 := by omega
          rw [show 192 * (8 * dg + i) + 8 * w = 1536 * dg + (192 * i + 8 * w) by omega, w1 _ (by omega), rowsOf_low ord st Pl hi, XorForm.eval_eq_of_check _ (hs i hi w hw).1]
          exact nibS_eval (fun l hl ↦ (f0 _).trans (hlo l hl w hw)) i
        · obtain ⟨i, rfl⟩ : ∃ i, r = 8 * dg + (4 + i) := ⟨r - 8 * dg - 4, by omega⟩
          have hi : i < 4 := by omega
          rw [show 192 * (8 * dg + (4 + i)) + 8 * w = 1536 * dg + (192 * (4 + i) + 8 * w) by omega, w1 _ (by omega), rowsOf_high ord st Pl hi, XorForm.eval_eq_of_check _ (hs i hi w hw).2]
          exact nibS_eval (fun l hl ↦ (f0 _).trans (hhi l hl w hw)) i
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl
  · obtain ⟨hc, hR'⟩ := mem (by simp)
    have h23 : dg ≠ 23 := by have := q1.symm.trans (cond1 hL.conds); simpa using this
    have kr := hL.kr g1
    refine cont s1 (by rw [ite_eq_right h23]; exact hL.at' rfl g1 h0.df h0.live hc limDig_ok) (fun _ ↦ ⟨(kr .rbp (by decide) rfl).trans dr.rbp, (kr .r12 (by decide) rfl).trans dr.r12,
      (kr .r13 (by decide) rfl).trans dr.r13, (kr .r14 (by decide) rfl).trans dr.r14, ?_, (hL.reg g3).trans f480, (hL.reg g5).trans (hf (272, sa) (by simp [digW])),
      (hL.reg g6).trans (hf (280, L.rows) (by simp [digW]))⟩) (fun h ↦ absurd h h23) hc hR'
    refine (hL.reg g4).trans ?_
    show ext .W64 (low .W64 (BitVec.ofNat 64 3200) + low .W64 (reg s0.data .rbx)) = _
    rw [low_W64, low_W64, ext_W64, dr.rbx, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, show 3200 * dg + 3200 = 3200 * (dg + 1) by omega]
  · exact absurd (q2.symm.trans (cond1 hL.conds)) (by simp)
  · obtain ⟨hc, hR'⟩ := mem (by simp)
    have h23 : dg = 23 := by have := q1.symm.trans (condAt hL.conds (List.mem_cons_of_mem _ List.mem_cons_self)); simpa using this
    have kr := hL.kr g2
    exact cont s1 (by rw [ite_eq_left h23]; exact hL.at' rfl g2 h0.df h0.live hc limDig_ok) (fun h ↦ absurd h23 h)
      (fun _ ↦ ⟨(hL.reg g8).trans (hf (8, fo) (by simp [digW])), (kr .rbp (by decide) rfl).trans dr.rbp, (hL.reg g7).trans (hf (256, 1#64) (by simp [digW]))⟩) hc hR'

/-- **The digits** (`530 → 1327`). -/
theorem dig_loop (B : Body L S' C k d0) (G : Grp L S' C d0 oa sa ord st) {Pl : ℕ → Part} {d1 : DataMem} (hP : PayAt L Pl d1) (hw : Fw L (digW L fo oa sa) d1) {P : MachineState → Prop}
    (cont : ∀ s1, At L S' k d0 1327 s1 → reg s1.data .r13 = fo → reg s1.data .rbp = rb → reg s1.data .rbx = 1#64 → Fw L (digW L fo oa sa) s1.data.dmem → Chg L S' limDig d1 s1.data.dmem → RowsAt L (rowsOf ord st Pl) 192 s1.data.dmem →
      Eventually C.tr P s1) :
    ∀ dg, dg < 24 → ∀ s, At L S' k d0 530 s → DigH L oa sa rb dg s.data → Chg L S' limDig d1 s.data.dmem → RowsAt L (rowsOf ord st Pl) (8 * dg) s.data.dmem → Eventually C.tr P s := by
  intro dg hd s h dh hc hR
  have hg := B.geo
  have hP1 : PayAt L Pl s.data.dmem := hP.keep hg hc (by decide)
  have hw1 : Fw L (digW L fo oa sa) s.data.dmem := hg.fw hw hc digW_avoids (by decide) (by decide)
  refine dig_sums B G hd h dh hP1 hw1 fun s1 h1 d1 c1 w1 lo1 hi1 ↦ ?_
  have hR1 : RowsAt L (rowsOf ord st Pl) (8 * dg) s1.data.dmem := fun r hr i hi ↦
    (hg.w c1 (by decide) (show 192 * r + 8 * i + 8 ≤ 36864 by omega) fun p hp ↦ by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact ⟨show 0 < 4 by decide, (by decide : ∀ q ∈ flDig, q.2 ≤ frB) q hq, fun h ↦ absurd h (show (0 : Nat) ≠ 2 by decide)⟩).trans (hR r hr i hi)
  refine fold_step B hd h1 d1 w1 lo1 hi1 hR1 fun s2 h2 n2 e2 c2 R2 ↦ ?_
  have hc2 := (hc.join (c1.mono fun p hp ↦ ⟨p, List.mem_append_left _ hp, rfl, Nat.le_refl _, Nat.le_refl _⟩)).join c2
  by_cases h23 : dg = 23
  · subst h23
    exact cont s2 h2 (e2 rfl).1 (e2 rfl).2.1 (e2 rfl).2.2 (hg.fw hw hc2 digW_avoids (by decide) (by decide)) hc2 R2
  · rw [ite_eq_right h23] at h2
    exact dig_loop B G hP hw cont (dg + 1) (by omega) s2 h2 (n2 h23) hc2 R2
termination_by dg => 24 - dg

/-- A word of a region that the body only reads. -/
theorem Rg.ld {T : Tp} {rs : List Rk} {ret a v : BitVec 64} {m : MachineData} {r o n : Nat} (hx : (T.rks rs)[r]? = some (.fx a n)) (h : Rg L S' C d0 a n) (hl : Live L S' d0 m.dmem)
    (ho : o + 8 ≤ n) (hv : wordAt d0 (a + BitVec.ofNat 64 o) = v) : (Sym.load r o 8).eval (T.env L rs m ret) = v :=
  (env_load hx).trans ((h.wd hl ho).trans hv)

/-- **The pointers that the rows' code follows**: the slot's vectors, the closure's words, the groups. -/
structure Ptr1 (L : Lay) (S' : Nat) (C : Conf) (d0 : DataMem) (sl fo gr oa sa : BitVec 64) : Prop where
  rSl : Rg L S' C d0 sl 72
  rFo : Rg L S' C d0 fo 24
  rGr : Rg L S' C d0 gr 48
  rowsP : wordAt d0 (sl + BitVec.ofNat 64 32) = L.rows
  rowsL : wordAt d0 (sl + BitVec.ofNat 64 40) = BitVec.ofNat 64 1
  grP : wordAt d0 (fo + BitVec.ofNat 64 8) = gr
  ordP : wordAt d0 (gr + BitVec.ofNat 64 8) = oa
  ordL : wordAt d0 (gr + BitVec.ofNat 64 16) = BitVec.ofNat 64 24
  stP : wordAt d0 (gr + BitVec.ofNat 64 32) = sa
  stL : wordAt d0 (gr + BitVec.ofNat 64 40) = BitVec.ofNat 64 24

/-- What the rows' code writes. -/
@[expose] def flRows : List (Nat × Nat) := (248, 296) :: (672, 704) :: flDig
@[expose] def limRows : List (Nat × Nat × Nat) := frl flRows ++ [(2, 0, rowsBytes)]

omit [Host] in
theorem limRows_ok : LimOk limRows := by
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨by decide, by decide⟩
  rcases List.mem_cons.1 hp with rfl | hp
  · exact ⟨by decide, by decide⟩
  · exact limDig_ok p hp

/-- **The rows' head** (`493 → 530`). -/
theorem rows_head (B : Body L S' C k d0) {sl gr bk : BitVec 64} (Q : Ptr1 L S' C d0 sl fo gr oa sa) {s0 : MachineState} (h0 : At L S' k d0 493 s0) (pr : PayR L bk rb s0.data)
    (w8 : L.w s0.data.dmem 0 8 = fo) (w16 : L.w s0.data.dmem 0 16 = sl) {P : MachineState → Prop}
    (cont : ∀ s1, At L S' k d0 530 s1 → DigH L oa sa rb 0 s1.data → Chg L S' (frl [(248, 296), (672, 704)]) s0.data.dmem s1.data.dmem → Fw L (digW L fo oa sa) s1.data.dmem →
      Eventually C.tr P s1) : Eventually C.tr P s0 := by
  have hg := B.geo
  let rs : List Rk := [.fx sl 72, .fx fo 24, .fx gr 48]
  have hT : headT.Ok L S' C d0 rs := by
    refine ⟨fun q hq ↦ ?_, rfl, ?_, fun i a n h ↦ ?_, by decide⟩
    · simp only [rs, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact Q.rSl
      · exact Q.rFo
      · exact Q.rGr
    · simp [rs, Rk.Off]
    · rcases i with _ | _ | _ | i <;> simp [rs, headT] at h ⊢
  have f0 : ∀ u, (Sym.load 0 u 8).eval (headT.env L rs s0.data 0) = L.w s0.data.dmem 0 u := fun u ↦ by
    have := env_w (T := headT) (L := L) (rs := rs) (ret := 0) (m := s0.data) (r := 0) (i := 0) (o := 0) (u := u) (n := 704) rfl
    rwa [Nat.zero_add] at this
  have l1 : (Sym.load 1 32 8).eval (headT.env L rs s0.data 0) = L.rows := Q.rSl.ld rfl h0.live (by decide) Q.rowsP
  have l2 : Ev (headT.env L rs s0.data 0) (.load 1 40 8) 1 := Q.rSl.ld rfl h0.live (by decide) Q.rowsL
  have l3 : (Sym.load 2 8 8).eval (headT.env L rs s0.data 0) = gr := Q.rFo.ld rfl h0.live (by decide) Q.grP
  have l4 : (Sym.load 3 8 8).eval (headT.env L rs s0.data 0) = oa := Q.rGr.ld rfl h0.live (by decide) Q.ordP
  have l5 : Ev (headT.env L rs s0.data 0) (.load 3 16 8) 24 := Q.rGr.ld rfl h0.live (by decide) Q.ordL
  have l6 : (Sym.load 3 32 8).eval (headT.env L rs s0.data 0) = sa := Q.rGr.ld rfl h0.live (by decide) Q.stP
  have l7 : Ev (headT.env L rs s0.data 0) (.load 3 40 8) 24 := Q.rGr.ld rfl h0.live (by decide) Q.stL
  have r14 : Ev (headT.env L rs s0.data 0) (.reg .r14) 1 := pr.r14
  have m1 : Ev (headT.env L rs s0.data 0) (minS (.load 1 40 8) (.reg .r14)) 1 := l2.ite r14 (l2.ult r14 (by decide) (by decide))
  have m2 : Ev (headT.env L rs s0.data 0) (minS (.load 3 40 8) (.load 3 16 8)) 24 := l7.ite l5 (l7.ult l5 (by decide) (by decide))
  have m3 : Ev (headT.env L rs s0.data 0) (minS (minS (.load 3 40 8) (.load 3 16 8)) (.lit 24)) 24 := m2.ite (.lit 24) (m2.ult (.lit 24) (by decide) (by decide))
  refine headT.go hg B.cs B.code h0.live hT (by decide) h0.rsp (fun _ h ↦ (nomatch h)) (fun q hq ↦ ?_) (fun _ h ↦ (nomatch h)) (fun _ h ↦ (nomatch h)) (ret := 0) wHead (fun lf hlf ↦ ?_) h0.pc
    fun lf hlf s1 hL ↦ ?_
  · simp only [headT, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · rw [env_base (x := .fx sl 72) rfl]
      exact ((f0 16).trans w16).trans (BitVec.add_zero _).symm
    · rw [env_base (x := .fx fo 24) rfl]
      exact ((f0 8).trans w8).trans (BitVec.add_zero _).symm
    · rw [env_base (x := .fx gr 48) rfl]
      exact l3.trans (BitVec.add_zero _).symm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
    rcases hlf with rfl | rfl | rfl <;> trivial
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlf
  rcases hlf with rfl | rfl | rfl
  · exact absurd ((m1.and_self.eq (.lit 0) (by decide) (by decide)).symm.trans (cond1 hL.conds)) (by decide)
  · exact absurd ((m2.and_self.eq (.lit 0) (by decide) (by decide)).symm.trans (cond1 hL.conds)) (by decide)
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := head_regs
  have kr := hL.kr g1
  have hc : Chg L S' (frl [(248, 296), (672, 704)]) s0.data.dmem s1.data.dmem := hL.chg g9 fun p hp ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨0, 0, 704, rfl, (0, 248, 296), by decide, rfl, by decide, by decide⟩
    · exact ⟨0, 0, 704, rfl, (0, 672, 704), by decide, rfl, by decide, by decide⟩
  have hw : ∀ u v, u + 8 ≤ 704 → (loadSym wHead.S2.mem 0 u 8 == v) = true → L.w s1.data.dmem 0 u = v.eval (headT.env L rs s0.data 0) := fun u v hu hv ↦ by
    have := hL.w (r := 0) (i := 0) (o := 0) (n := 704) (u := u) rfl hu
    rwa [Nat.zero_add, eq_of_beq hv] at this
  have g8' := List.all_eq_true.1 g8
  refine cont s1 (hL.at' rfl g1 h0.df h0.live hc (show ∀ p ∈ frl [(248, 296), (672, 704)], p.1 < 4 ∧ p.2.2 ≤ sz p.1 by decide)) ⟨(kr .rbp (by decide) rfl).trans pr.rbp, (kr .r12 (by decide) rfl).trans pr.r12, (hL.reg g6).trans pr.r12,
    (hL.reg g7).trans m1, (hL.reg g3).trans (l4.trans (BitVec.add_zero _).symm), hL.reg g2, (hL.reg g4).trans l6, (hL.reg g5).trans l1⟩ hc ?_
  intro p hp
  simp only [digW, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hg.w (o := 8) hc (by decide) (by decide) (by decide)).trans w8
  · exact (hw 248 _ (by decide) (g8' (248, .load 3 8 8) (by simp))).trans l4
  · exact (hw 256 _ (by decide) (g8' (256, .load 1 40 8) (by simp))).trans l2
  · exact hw 264 _ (by decide) (g8' (264, .lit 1) (by simp))
  · exact (hw 272 _ (by decide) (g8' (272, .load 3 32 8) (by simp))).trans l6
  · exact (hw 280 _ (by decide) (g8' (280, .load 1 32 8) (by simp))).trans l1
  · exact (hw 288 _ (by decide) (g8' (288, minS (minS (.load 3 40 8) (.load 3 16 8)) (.lit 24)) (by simp))).trans m3
  · exact (hw 672 _ (by decide) (g8' (672, .load 1 32 8) (by simp))).trans l1

/-- **The rows** (`493 → 1327`): the rows' block holds `rowsOf`'s rows. -/
theorem rows_stage (B : Body L S' C k d0) (G : Grp L S' C d0 oa sa ord st) {sl gr bk : BitVec 64} (Q : Ptr1 L S' C d0 sl fo gr oa sa) {Pl : ℕ → Part} {s0 : MachineState}
    (h0 : At L S' k d0 493 s0) (pr : PayR L bk rb s0.data) (w8 : L.w s0.data.dmem 0 8 = fo) (w16 : L.w s0.data.dmem 0 16 = sl) (hP : PayAt L Pl s0.data.dmem) {P : MachineState → Prop}
    (cont : ∀ s1, At L S' k d0 1327 s1 → reg s1.data .r13 = fo → reg s1.data .rbp = rb → reg s1.data .rbx = 1#64 → L.w s1.data.dmem 0 672 = L.rows → Chg L S' limRows s0.data.dmem s1.data.dmem → RowsAt L (rowsOf ord st Pl) 192 s1.data.dmem →
      Eventually C.tr P s1) : Eventually C.tr P s0 := by
  refine rows_head B Q h0 pr w8 w16 fun s1 h1 dh c1 w1 ↦ ?_
  have c1' : Chg L S' limRows s0.data.dmem s1.data.dmem := c1.mono fun p hp ↦ ⟨p, by simp only [frl, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> decide,
    rfl, Nat.le_refl _, Nat.le_refl _⟩
  exact dig_loop B G (hP.keep B.geo c1 (by decide)) w1 (fun s2 h2 e1 e2 e3 w2 c2 R2 ↦ cont s2 h2 e1 e2 e3 (w2 (672, L.rows) (by simp [digW]))
    (c1'.join (c2.mono fun p hp ↦ ⟨p, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp), rfl, Nat.le_refl _, Nat.le_refl _⟩)) R2) 0 (by decide) s1 h1 dh (fun _ _ _ ↦ rfl)
    fun _ h ↦ absurd h (Nat.not_lt_zero _)

end

end

end ProverX64V3Clmul.KeccakGkr.Layer.Buckets
