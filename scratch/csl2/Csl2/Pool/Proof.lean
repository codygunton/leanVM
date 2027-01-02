import Csl2.Pool.Site

/-!
# The site's invariant is kept by every move
-/

namespace Csl2.Pool

open ProverAsm.Threads

variable {S : Site} {V : Mem}

/-! ## The programs at their places -/

theorem not_claim (hS : S.Ok) {pc : Nat} (h : pc < 20) : ¬ (S.c0 ≤ pc ∧ pc < S.c1) ∧ pc ≠ S.c1 := by
  have := hS.c0; have := hS.c01; omega

theorem dprog_lo (hS : S.Ok) {pc : Nat} (h : pc < 20) : dprog S pc = dlo S pc := by
  obtain ⟨h1, h2⟩ := not_claim hS h
  simp only [dprog, h1, h2, if_false]

theorem wprog_lo (hS : S.Ok) {pc : Nat} (h : pc < 20) : wprog S pc = wlo S pc := by
  obtain ⟨h1, h2⟩ := not_claim hS h
  simp only [wprog, h1, h2, if_false]

theorem prog_cl {w : Bool} {pc : Nat} (h : S.c0 ≤ pc ∧ pc < S.c1) : prog S w pc = .cl := by
  cases w <;> simp [prog, dprog, wprog, h]

theorem dprog_c1 (hS : S.Ok) : dprog S S.c1 = .br (fun _ => true) 6 := by
  have := hS.c01; simp [dprog]

theorem wprog_c1 (hS : S.Ok) : wprog S S.c1 = .br (fun _ => true) 7 := by
  have := hS.c01; simp [wprog]

/-! ## Buffers -/

/-- The buffer after a step that wrote `es`. -/
def addG (b : List (List Ent)) (es : List Ent) : List (List Ent) := if es.isEmpty then b else b ++ [es]

theorem addG_flatten (b : List (List Ent)) (es : List Ent) : (addG b es).flatten = b.flatten ++ es := by
  unfold addG; split <;> simp_all

theorem addG_vw (m : Mem) (b : List (List Ent)) (es : List Ent) :
    vw m (addG b es) = es.foldl Ent.apply (vw m b) := by
  simp [vw, addG_flatten, List.foldl_append]

theorem addG_nil (b : List (List Ent)) : addG b [] = b := rfl

theorem addG_disj {b : List (List Ent)} {es : List Ent} (hb : DisjG b) (he : es.Pairwise Disj) :
    DisjG (addG b es) := by
  unfold addG; split
  · exact hb
  · intro g hg; simp at hg; rcases hg with hg | rfl; exact hb g hg; exact he

theorem addG_wr {b : List (List Ent)} {es : List Ent} (hb : OnWr S b) (he : ∀ e ∈ es, ∀ x ∈ e.bytes, S.wr x.1) :
    OnWr S (addG b es) := by
  intro e h; rw [addG_flatten] at h; rcases List.mem_append.mp h with h | h; exact hb e h; exact he e h

/-! ## Words -/

theorem get_apply_eq (m : Mem) (a : Addr) (v : UInt8) : get (Ent.apply m ⟨[(a, some v)], false, false⟩) a = v := by
  simp [get, Ent.apply, put]

theorem get_apply_ne (m : Mem) {a q : Addr} (v : UInt8) (h : a ≠ q) :
    get (Ent.apply m ⟨[(a, some v)], false, false⟩) q = get m q := by
  simp [get, Ent.apply, put, Ne.symm h]

theorem apply_ne (m : Mem) {a q : Addr} (v : UInt8) (h : a ≠ q) :
    Ent.apply m ⟨[(a, some v)], false, false⟩ q = m q := by
  simp [Ent.apply, put, Ne.symm h]

theorem agree_apply_word (hS : S.Ok) {m m' : Mem} {a : Addr} (v : UInt8) (ha : ∀ q, S.X q → a ≠ q)
    (h : Agree S.X m m') : Agree S.X (Ent.apply m ⟨[(a, some v)], false, false⟩) m' :=
  fun q hq => (apply_ne m v (ha q hq)).trans (h q hq)

theorem word_off {b : List (List Ent)} (hb : OnWr S b) {q : Addr} (hq : ¬ S.wr q) (m : Mem) :
    vw m b q = m q :=
  foldl_off _ (fun e he x hx hxq => hq (by rw [← hxq]; exact hb e he x hx)) m

/-! ## The start and the end -/

theorem inv_start (hS : S.Ok) {S0 : Sys TL Mem Ent Unit} (h0 : Start S S0) : Inv S (S0.view (arch S) 0) S0 := by
  obtain ⟨r0, ht0⟩ := h0.t0
  obtain ⟨r1, ht1⟩ := h0.t1
  refine ⟨0, r0, 0, r1, none, ht0, ht1, fun j hj => ⟨h0.none j hj, h0.bj j hj⟩, .inl ⟨?_, rfl⟩⟩
  exact {
    hpD := by omega
    closed := h0.closed
    hpW := by omega
    w1 := by omega
    b1 := h0.b1
    fenced := h0.fenced
    onXW := fun e he x hx => .inl (h0.b0 e he x hx)
    d0 := h0.b0d
    noE := fun _ e he ⟨x, hx, hxe⟩ => (hS.apart x.1 (h0.b0 e he x hx)).2.2.1 hxe
    last := by omega
    view := fun _ _ => rfl
    vctr := by omega
    vexi := by omega
    frame := fun q hq _ => (foldl_off _ (fun e he x hx hxq => hq (by rw [← hxq]; exact h0.b0 e he x hx)) _).symm }

theorem inv_out (hS : S.Ok) {St : Sys TL Mem Ent Unit} (h : Inv S V St) {t : Thr TL}
    (ht : St.thr 0 = some t) (hout : t.st.pc = 9) : Out S V St := by
  obtain ⟨pD, rD, pW, rW, cl, h0, h1, -, hP⟩ := h
  rw [h0] at ht; cases ht
  change pD = 9 at hout; subst hout
  rcases hP with ⟨hP, -⟩ | hP
  · exact absurd hP.hpD (by omega)
  have hj := hP.j (by omega)
  have h9 := hP.r9 rfl
  have h2 := hP.r2 (.inr rfl)
  by_cases hw : Wj pW rW
  · have h1' : rD 1 = 1 := by simp [hj, cnt, hw]
    have h8 : pW = 8 := by
      rw [h9, h1'] at h2; rcases h2 with h2 | h2; exact absurd h2 (by decide); exact h2.2
    subst h8
    have hb1 := hP.b8 rfl
    have hb0 := hP.b0n (by omega)
    refine ⟨?_, hb1, fun t' ht' => ?_, hb0, fun q hq hw => by rw [view_eq, hb0, vw_nil rfl]; exact hP.frame q hq hw⟩
    · rcases hcl : cl with _ | (_ | _)
      · exact absurd (hP.clN.mp hcl).1 (by omega)
      · exact (hP.xD hcl).2.2 (by omega)
      · have hpost := (hP.xW hcl).2.2.2 rfl
        rcases hP.e0 with he | ⟨he, -⟩
        · rw [view_eq, vw_nil he]; exact hpost
        · simp [hcl] at he
    · rw [h1] at ht'; cases ht'; exact .inl rfl
  · have h1' : rD 1 = 0 := by simp [hj, cnt, hw]
    have hnw : ¬ 6 ≤ pW := fun h => hw (.inl (by omega))
    have hcl : cl = some false := by
      rcases hcl : cl with _ | (_ | _)
      · exact absurd (hP.clN.mp hcl).1 (by omega)
      · rfl
      · exact absurd (hP.clW hcl) hnw
    have hb1 : St.buf 1 = [] := hP.n1 (by simp [hcl])
    have hent : get St.mem S.ent = 0x80 := by rw [hP.ent]; simp [cnt, hw]
    have hb0 := hP.b0n (by omega)
    refine ⟨(hP.xD hcl).2.2 (by omega), hb1, fun t' ht' => ?_, hb0,
      fun q hq hw => by rw [view_eq, hb0, vw_nil rfl]; exact hP.frame q hq hw⟩
    rw [h1] at ht'; cases ht'
    refine .inr ⟨by rw [hent]; decide, ?_⟩
    simp only
    have h5 : pW < 5 := by
      rcases hP.hpW with h | h
      · exact Nat.lt_of_not_le fun h' => hw (.inl h')
      · exact absurd (hP.wC h) (by simp [hcl])
    by_cases h3 : pW = 3
    · subst h3; exact .inr (.inl ⟨rfl, by rw [(hP.w23 (.inr rfl)).1, hent]; decide⟩)
    by_cases h4 : pW = 4
    · subst h4
      rcases hP.w4 rfl with h | h
      · exact .inr (.inr ⟨rfl, h⟩)
      · exact absurd (.inr ⟨rfl, h⟩) hw
    exact .inl (by omega)

end Csl2.Pool
