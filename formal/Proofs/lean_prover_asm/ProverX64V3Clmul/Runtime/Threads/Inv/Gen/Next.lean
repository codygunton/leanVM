import ProverX64V3Clmul.Runtime.Threads.Inv.Gen.Inv

/-!
# The invariant's bookkeeping: a step's data, the claim map and `Pub` rebuilt around one thread

- `SD`: what a step of thread `i` does to the state (`step_shape`'s two moving cases): a buffered step on its view,
  or a step on memory with its buffer empty; `sd_view`: either way thread `i`'s new view of a tracked byte is its
  old view with the step's entries applied; `sd_quiet`, `sd_word`: a step whose entries leave the tracked bytes
  keeps every view of them, and a locked step setting one word keeps every other;
- `claimSt_next`: a move that is not claim `c`'s keeps its place in the ghost claim map;
- `pub_next`: `Pub` after a move of thread `i`, from the new state's facts about the words and about thread `i`:
  the other threads' clauses carry over.
-/

namespace ProverAsm.Threads.Inv.Gen

open ProverAsm.Threads

variable {L M B G : Type} {A : Arch L M B G} {R : Rd M B} {C : Cls L} {P : Site} {V : M}
  {Prog : Nat → BitVec 64 → L → L → M → (BitVec 64 → Prop) → Prop → Prop} {Hb : Nat → BitVec 64 → Prop} {fl : Prop} {Lo : G → BitVec 64 → Prop} {Post : Nat → M → Prop} {Lc Lw : G → Prop}

/-! ## A step's data -/

/-- **A moving step of thread `i`** at the state `s`, the library's state `g` after it, its entries `es`. -/
def SD (A : Arch L M B G) (S S' : Sys L M B G) (i : Nat) (s : L) (g : G) (es : List B) : Prop :=
  (∀ j, j ≠ i → S'.buf j = S.buf j) ∧
  ((¬ A.direct s ∧ S'.mem = A.view S.mem (A.landed s g es) ∧
      S'.buf i = (if (A.held s g es).isEmpty then S.buf i else S.buf i ++ [A.held s g es])) ∨
    (S.buf i = [] ∧ S'.mem = A.view S.mem es ∧ S'.buf i = []))

section
variable {S S' : Sys L M B G} {i : Nat} {s : L} {g : G} {es : List B}

theorem held_flat (h : S'.buf i = (if (A.held s g es).isEmpty then S.buf i else S.buf i ++ [A.held s g es])) :
    (S'.buf i).flatten = (S.buf i).flatten ++ A.held s g es ∧
      ∀ g' ∈ S'.buf i, g' ∈ S.buf i ∨ g' = A.held s g es := by
  rw [h]
  split
  · rename_i he
    rw [List.isEmpty_iff.mp he]
    exact ⟨by simp, fun g' hg' ↦ .inl hg'⟩
  · exact ⟨by simp, fun g' hg' ↦ by simpa using hg'⟩

theorem held_mem {e : B} (he : e ∈ A.held s g es) : e ∈ es := (List.mem_filter.mp he).1

variable (hL : Laws A R)
include hL

/-- **Thread `i`'s new view of a tracked byte**: its old view with the step's entries applied. -/
theorem sd_view (hnow : ∀ e ∈ es, A.now s g e = true → ∀ x, P.Trk x → ¬ R.Names e x) (hsd : SD A S S' i s g es) {x : BitVec 64} (hx : P.Trk x) :
    R.byte (S'.view A i) x = R.lv es x (R.byte (S.view A i) x) := by
  have hn : ∀ e ∈ es, A.now s g e = true → ¬ R.Names e x := fun e he hne ↦ hnow e he hne x hx
  rw [byte_sview hL, byte_sview hL]
  rcases hsd.2 with ⟨-, hm, hb⟩ | ⟨hb, hm, hb'⟩
  · rw [(held_flat hb).1, lv_append, hm, byte_view hL, landed_lv hn, held_lv hn]
  · rw [hb, hb', hm, byte_view hL]; rfl

/-- **A step whose entries leave the tracked bytes** keeps every view of them, memory, and the tracked entries of
every buffer; its new group, if any, names no tracked byte. -/
theorem sd_quiet (hsd : SD A S S' i s g es) (hq : Q A R P s (S.view A i) es) :
    Agree R P.Trk S'.mem S.mem ∧ (∀ j, Agree R P.Trk (S'.view A j) (S.view A j)) ∧
    (∀ j, ∀ e ∈ (S'.buf j).flatten, ∀ x, R.Names e x → P.Trk x → e ∈ (S.buf j).flatten) ∧
    (∀ j, ∀ g' ∈ S'.buf j, g' ∈ S.buf j ∨ ∀ e ∈ g', ∀ x, R.Names e x → ¬ P.Trk x) := by
  rcases hsd with ⟨hbj, ⟨hd, hm, hb⟩ | ⟨hb, hm, hb'⟩⟩
  · have hoff : Off R P.Trk es := hq.resolve_right fun h ↦ hd h.1
    have hmem : Agree R P.Trk S'.mem S.mem := fun x hx ↦ by
      rw [hm, byte_view hL, landed_lv (fun e he _ hn ↦ hoff e he x hn hx)]
    refine ⟨hmem, fun j x hx ↦ ?_, fun j e he x hn hx ↦ ?_, fun j g' hg' ↦ ?_⟩
    · rw [byte_sview hL, byte_sview hL, hmem x hx]
      by_cases hj : j = i
      · subst hj
        rw [(held_flat hb).1, lv_append, held_lv (fun e he _ hn ↦ hoff e he x hn hx),
          lv_off (fun e he hn ↦ hoff e he x hn hx)]
      · rw [hbj j hj]
    · by_cases hj : j = i
      · subst hj
        rw [(held_flat hb).1] at he
        rcases List.mem_append.mp he with he | he
        · exact he
        · exact absurd hx (hoff e (held_mem he) x hn)
      · rwa [hbj j hj] at he
    · by_cases hj : j = i
      · subst hj
        rcases (held_flat hb).2 g' hg' with h | rfl
        · exact .inl h
        · exact .inr fun e he x hn ↦ hoff e (held_mem he) x hn
      · rw [hbj j hj] at hg'; exact .inl hg'
  · have hv : S.view A i = S.mem := by simp [Sys.view, hb, Arch.view]
    rw [hv] at hq
    have hmem : Agree R P.Trk S'.mem S.mem := fun x hx ↦ by
      rw [hm]
      rcases hq with hq | ⟨-, hq⟩
      · rw [byte_view hL, lv_off (fun e he hn ↦ hq e he x hn hx)]
      · exact hq x hx
    have hbuf : ∀ j, S'.buf j = S.buf j := fun j ↦ by
      by_cases hj : j = i
      · subst hj; rw [hb, hb']
      · exact hbj j hj
    refine ⟨hmem, fun j x hx ↦ ?_, fun j e he _ _ _ ↦ by rwa [hbuf j] at he, fun j g' hg' ↦ .inl (by rwa [hbuf j] at hg')⟩
    rw [byte_sview hL, byte_sview hL, hbuf j, hmem x hx]

end

/-- **A locked step on memory setting the word at `a`**: thread `i`'s buffer was empty, every buffer is as it
was, and every tracked byte off the word keeps its value in memory and in every view. -/
theorem sd_word (hL : Laws A R) {S S' : Sys L M B G} {i : Nat} {s : L} {g : G} {es : List B}
    (hsd : SD A S S' i s g es) (hd : A.direct s) {a : BitVec 64} {v : Nat} (hs : Sets A R P (S.view A i) es a v) :
    S.buf i = [] ∧ (∀ j, S'.buf j = S.buf j) ∧ (∀ x, P.Trk x → ¬ In8 a x → R.byte S'.mem x = R.byte S.mem x) ∧
    (∀ j x, P.Trk x → ¬ In8 a x → R.byte (S'.view A j) x = R.byte (S.view A j) x) ∧ W R S' a = v := by
  rcases hsd with ⟨hbj, ⟨hd', -⟩ | ⟨hb, hm, hb'⟩⟩
  · exact absurd hd hd'
  · have hv : S.view A i = S.mem := by simp [Sys.view, hb, Arch.view]
    rw [hv] at hs
    have hbuf : ∀ j, S'.buf j = S.buf j := fun j ↦ by
      by_cases hj : j = i
      · subst hj; rw [hb, hb']
      · exact hbj j hj
    have hmem : ∀ x, P.Trk x → ¬ In8 a x → R.byte S'.mem x = R.byte S.mem x := fun x hx ha ↦ by
      rw [hm]; exact hs.1 x hx ha
    refine ⟨hb, hbuf, hmem, fun j x hx ha ↦ ?_, by unfold W; rw [hm]; exact hs.2⟩
    rw [byte_sview hL, byte_sview hL, hbuf j, hmem x hx ha]

/-! ## The private bytes -/

/-- **A move of thread `i` keeps every other thread's pointer, its view of its private bytes, its state, and its
view of the bytes it holds (`Hb`).** -/
def PvK0 (A : Arch L M B G) (R : Rd M B) (C : Cls L) (P : Site) (Hb : Nat → BitVec 64 → Prop) (S S' : Sys L M B G)
    (i : Nat) : Prop :=
  ∀ j < P.T, j ≠ i → tbOf S' j = tbOf S j ∧ Agree R (C.pv (tbOf S j)) (S'.view A j) (S.view A j) ∧
    (S'.thr j).map Thr.st = (S.thr j).map Thr.st ∧ Agree R (Hb j) (S'.view A j) (S.view A j)

/-- **`PvK0`, and every other thread's view moved within the shared words' rely (`ShR`).** -/
def PvK (A : Arch L M B G) (R : Rd M B) (C : Cls L) (P : Site) (Hb : Nat → BitVec 64 → Prop) (S S' : Sys L M B G)
    (i : Nat) : Prop :=
  ∀ j < P.T, j ≠ i → tbOf S' j = tbOf S j ∧ Agree R (C.pv (tbOf S j)) (S'.view A j) (S.view A j) ∧
    (S'.thr j).map Thr.st = (S.thr j).map Thr.st ∧ Agree R (Hb j) (S'.view A j) (S.view A j) ∧
    ShR R P (S.view A j) (S'.view A j) ∧ Agree R C.ro (S'.view A j) (S.view A j)

theorem PvK0.withSh {S S' : Sys L M B G} {i : Nat} (h : PvK0 A R C P Hb S S' i)
    (hs : ∀ j < P.T, j ≠ i → ShR R P (S.view A j) (S'.view A j))
    (hr : ∀ j < P.T, j ≠ i → Agree R C.ro (S'.view A j) (S.view A j)) : PvK A R C P Hb S S' i := fun j hj hji ↦
  let ⟨a, b, c, d⟩ := h j hj hji
  ⟨a, b, c, d, hs j hj hji, hr j hj hji⟩

/-- **Thread `i`'s new view of a byte no entry landing at once names**: its old view with the step's entries
applied. -/
theorem sd_viewX (hL : Laws A R) {S S' : Sys L M B G} {i : Nat} {s : L} {g : G} {es : List B} {x : BitVec 64}
    (hn : ∀ e ∈ es, A.now s g e = true → ¬ R.Names e x) (hsd : SD A S S' i s g es) :
    R.byte (S'.view A i) x = R.lv es x (R.byte (S.view A i) x) := by
  rw [byte_sview hL, byte_sview hL]
  rcases hsd.2 with ⟨-, hm, hb⟩ | ⟨hb, hm, hb'⟩
  · rw [(held_flat hb).1, lv_append, hm, byte_view hL, landed_lv hn, held_lv hn]
  · rw [hb, hb', hm, byte_view hL]; rfl

/-- **Another thread's view of a byte no entry of the step names** is as it was. -/
theorem sd_other (hL : Laws A R) {S S' : Sys L M B G} {i j : Nat} {s : L} {g : G} {es : List B} {x : BitVec 64}
    (hn : ∀ e ∈ es, ¬ R.Names e x) (hsd : SD A S S' i s g es) (hji : j ≠ i) :
    R.byte (S'.view A j) x = R.byte (S.view A j) x := by
  rw [byte_sview hL, byte_sview hL, hsd.1 j hji]
  congr 1
  rcases hsd.2 with ⟨-, hm, -⟩ | ⟨-, hm, -⟩
  · rw [hm, byte_view hL]; exact lv_off (fun e he ↦ hn e (List.mem_filter.mp he).1) _
  · rw [hm, byte_view hL, lv_off hn]

/-- A step whose entries leave the tracked bytes keeps them, applied to the view it read. -/
theorem q_view (hL : Laws A R) {s : L} {m : M} {es : List B} (hq : Q A R P s m es) : Agree R P.Trk (A.view m es) m :=
  fun x hx ↦ by
    rcases hq with hq | ⟨-, hq⟩
    · rw [byte_view hL, lv_off fun e he hn ↦ hq e he x hn hx]
    · exact hq x hx

/-! ## The claim map -/

theorem thr_some {o : Option (Thr L)} {s : L} (h : o.map Thr.st = some s) : ∃ t, o = some t := by
  cases o with
  | none => cases h
  | some t => exact ⟨t, rfl⟩

/-- A thread still there at the same state. -/
theorem thr_st {S S' : Sys L M B G} {j : Nat} (hs : (S'.thr j).map Thr.st = (S.thr j).map Thr.st) {t : Thr L}
    (ht : S.thr j = some t) : ∃ t', S'.thr j = some t' ∧ t'.st = t.st := by
  rw [ht] at hs
  cases h : S'.thr j with
  | none => rw [h] at hs; cases hs
  | some t' => rw [h] at hs; exact ⟨t', rfl, Option.some.inj hs⟩

/-- The claim map reads memory, the buffers, the threads' pointers and states only. -/
theorem claimSt_congr {S S' : Sys L M B G} {ps : Nat → Ph} {ls : Nat → L} {c : Nat} (hm : S'.mem = S.mem)
    (hb : S'.buf = S.buf) (ht : ∀ j, tbOf S' j = tbOf S j)
    (hs : ∀ j, (S'.thr j).map Thr.st = (S.thr j).map Thr.st) (h : ClaimSt A R P V Prog Post Hb fl S ps ls c) :
    ClaimSt A R P V Prog Post Hb fl S' ps ls c := by
  have hv : ∀ j, S'.view A j = S.view A j := fun j ↦ by simp only [Sys.view, hm, hb]
  rcases h with ⟨h1, h2, h3⟩ | ⟨k, hk, h1, h2, h3⟩ | ⟨k, hk, h1, ⟨t, htk, h2⟩, h3⟩ | ⟨h0, h1, k, hk, h2, h3⟩
  · exact .inl ⟨by unfold W; rw [hm]; exact h1, by rw [hm]; exact h2, fun j hj ↦ by unfold NoW; rw [hb]; exact h3 j hj⟩
  · exact .inr (.inl ⟨k, hk, h1, by rw [hm]; exact h2, fun j hj ↦ by unfold NoW; rw [hb]; exact h3 j hj⟩)
  · obtain ⟨t', ht', he⟩ := thr_st (hs k) htk
    exact .inr (.inr (.inl ⟨k, hk, h1, ⟨t', ht', by rw [he, ht, hv]; exact h2⟩,
      fun j hj hjk ↦ by unfold NoW; rw [hb]; exact h3 j hj hjk⟩))
  · exact .inr (.inr (.inr ⟨by unfold W; rw [hm]; exact h0, h1, k, hk, by rw [hv]; exact h2,
      fun j hj hjk ↦ by unfold NoW; rw [hb]; exact h3 j hj hjk⟩))

/-- **A move that is not claim `c`'s keeps its place in the ghost claim map**: thread `i` holds `c` neither
before nor after (or stays at the same phase, outside a claim), claim `c`'s output keeps its memory, every view its
claim's bytes, no buffer gains an entry on its output, and the counter does not pass it by; the flag may grow. -/
theorem claimSt_next (hcl : Claims A R C P V Prog Post Lc Lo) {S S' : Sys L M B G} {ps ps' : Nat → Ph} {ls ls' : Nat → L}
    {i c : Nat} (h : ClaimSt A R P V Prog Post Hb fl S ps ls c) (hpv : PvK A R C P Hb S S' i) (hps : ∀ j, j ≠ i → ps' j = ps j)
    (hls : ∀ j, j ≠ i → ls' j = ls j)
    (hno : (ps i).holds c ∨ (ps' i).holds c → ps' i = ps i ∧ ∀ c', ps i ≠ .claim c')
    (hm : Agree R (P.wr c) S'.mem S.mem) (hv : ∀ j < P.T, Agree R (P.Xc c) (S'.view A j) (S.view A j))
    (hw : ∀ j < P.T, NoW R P S j c → NoW R P S' j c)
    (hu : W R S P.ctr ≤ c → W R S' P.ctr ≤ c) (hd : c < W R S P.ctr → c < W R S' P.ctr)
    {Hb' : Nat → BitVec 64 → Prop} (hHb : ∀ j, j ≠ i → Hb' j = Hb j) {fl' : Prop} (hfl : fl → fl') :
    ClaimSt A R P V Prog Post Hb' fl' S' ps' ls' c := by
  have hsame : ∀ j, ps' j = ps j ∨ (j = i ∧ ¬ (ps i).holds c ∧ ¬ (ps' i).holds c) := fun j ↦ by
    by_cases hji : j = i
    · subst hji
      by_cases hh : (ps j).holds c ∨ (ps' j).holds c
      · exact .inl (hno hh).1
      · exact .inr ⟨rfl, fun h ↦ hh (.inl h), fun h ↦ hh (.inr h)⟩
    · exact .inl (hps j hji)
  rcases h with ⟨h1, h2, h3⟩ | ⟨j, hj, h1, h2, h3⟩ | ⟨j, hj, h1, h2, h3⟩ | ⟨h0, h1, j, hj, h2, h3⟩
  · exact .inl ⟨hu h1, fun x hx ↦ (hm x hx).trans (h2 x hx), fun k hk ↦ hw k hk (h3 k hk)⟩
  · rcases hsame j with hj' | ⟨hji, hn, -⟩
    · exact .inr (.inl ⟨j, hj, by rw [hj']; exact h1, fun x hx ↦ (hm x hx).trans (h2 x hx),
        fun k hk ↦ hw k hk (h3 k hk)⟩)
    · rw [← hji, h1] at hn; exact absurd rfl hn
  · have hji : j ≠ i := fun hji ↦ by
      subst hji; exact (hno (.inl (by rw [h1]; rfl))).2 c h1
    obtain ⟨t, ht, h2⟩ := h2
    obtain ⟨t', ht', he⟩ := thr_st (hpv j hj hji).2.2.1 ht
    refine .inr (.inr (.inl ⟨j, hj, by rw [hps j hji]; exact h1, ⟨t', ht', ?_⟩,
      fun k hk hkj ↦ hw k hk (h3 k hk hkj)⟩))
    rw [hls j hji, (hpv j hj hji).1, he, hHb j hji]
    exact hcl.mono _ _ _ _ _ _ _ _ (hcl.frame c _ _ _ _ _ _ _ h2 (fun x hx ↦ (hv j hj x hx).symm)
      (fun x hx ↦ ((hpv j hj hji).2.1 x hx).symm) (fun x hx ↦ ((hpv j hj hji).2.2.2.2.2 x hx).symm)
      (fun x hx ↦ ((hpv j hj hji).2.2.2.1 x hx).symm) (hpv j hj hji).2.2.2.2.1) hfl
  · refine .inr (.inr (.inr ⟨hd h0, fun k hk hkc ↦ ?_, j, hj, hcl.postFrame c _ _ h2 fun x hx ↦ (hv j hj x hx).symm,
      fun k hk hkj ↦ hw k hk (h3 k hk hkj)⟩))
    rcases hsame k with hk' | ⟨rfl, -, hn⟩
    · rw [hk'] at hkc; exact h1 k hk hkc
    · exact hn hkc

/-! ## `Pub` around one thread -/

/-- **`Pub` after a move of thread `i`**, from the new state's words and thread `i`'s new facts; every other
thread's clauses carry over (its phase, state, buffer and joins as they were; the generation and the counter
not fallen). -/
theorem pub_next {S S' : Sys L M B G} {ps ps' : Nat → Ph} {ls ls' : Nat → L} {jc jc' : Nat → Nat}
    (hP : Pub A R C P V Prog Post Hb fl S ps ls jc) {i : Nat}
    (hps : ∀ j, j ≠ i → ps' j = ps j) (hls : ∀ j, j ≠ i → ls' j = ls j) (hjc : ∀ j, j ≠ i → jc' j = jc j)
    (hbuf : ∀ j, j ≠ i → S'.buf j = S.buf j)
    (hp0 : i = 0 → (ps' 0).disp) (hpi : 1 ≤ i → (ps' i).wrk)
    (hgen : W R S' P.gen = if ps' 0 = .bump then P.G0 else P.G0 + 1) (hgle : W R S P.gen ≤ W R S' P.gen)
    (hremi : 1 ≤ i → ps' i ≠ .start → C.rem (ls' i) ≤ W R S' P.gen)
    (hcapi : 1 ≤ i → (ps' i = .start → jc' i = 0) ∧ jc' i ≤ cap P.G0 (C.rem (ls' i)) ∧
      (ps' i = .gated → jc' i < cap P.G0 (C.rem (ls' i))))
    (hjc0 : jc' 0 = 0)
    (hent : W R S' P.ent = sumTo jc' P.T + if (ps' 0).cl0 then closedBit else 0)
    (hbal : sumTo jc' P.T = W R S' P.exi + nJ P ps')
    (hwait : ∀ j, ps' 0 = .wait j → j = sumTo jc' P.T) (hout : ps' 0 = .out → nJ P ps' = 0)
    (hctr : W R S' P.ctr % P.b = 0 ∧ W R S' P.ctr + 1 ≤ P.n + P.b * (W R S' P.exi + nX P ps' + 1))
    (hcle : W R S P.ctr ≤ W R S' P.ctr)
    (hticki : ∀ c, (ps' i).holds c → c % P.b = 0 ∧ c < W R S' P.ctr)
    (htcli : ∀ c, ps' i = .claim c → c < P.n)
    (huniqi : ∀ c, (ps' i).holds c → ∀ j < P.T, j ≠ i → ¬ (ps j).holds c)
    (hrd : Agree R P.rd S'.mem V)
    (hbufi : ∀ e ∈ (S'.buf i).flatten, ∀ x, R.Names e x → P.Trk x →
      (∃ c, P.Cl c ∧ P.wr c x) ∧ (ps' i).bt)
    {Hb' : Nat → BitVec 64 → Prop} {fl' : Prop} (hclaims : ∀ c, P.Cl c → ClaimSt A R P V Prog Post Hb' fl' S' ps' ls' c)
    (htdi : ∀ g ∈ S'.buf i, TD R P.Trk g) (hdrawn : (ps' 0).d0 P.n → P.n ≤ W R S' P.ctr) :
    Pub A R C P V Prog Post Hb' fl' S' ps' ls' jc' where
  p0 := by
    by_cases h0 : i = 0
    · exact hp0 h0
    · rw [hps 0 (Ne.symm h0)]; exact hP.p0
  pw j h1 hj := by
    by_cases hji : j = i
    · subst hji; exact hpi h1
    · rw [hps j hji]; exact hP.pw j h1 hj
  gen := hgen
  rem j h1 hj hs := by
    by_cases hji : j = i
    · subst hji; exact hremi h1 hs
    · rw [hps j hji] at hs; rw [hls j hji]; exact Nat.le_trans (hP.rem j h1 hj hs) hgle
  cap j h1 hj := by
    by_cases hji : j = i
    · subst hji; exact hcapi h1
    · rw [hps j hji, hls j hji, hjc j hji]; exact hP.cap j h1 hj
  jc0 := hjc0
  ent := hent
  bal := hbal
  wait := hwait
  out := hout
  ctr := hctr
  tick j c hj hh := by
    by_cases hji : j = i
    · subst hji; exact hticki c hh
    · rw [hps j hji] at hh
      have := hP.tick j c hj hh
      exact ⟨this.1, Nat.lt_of_lt_of_le this.2 hcle⟩
  tcl j c hj hc := by
    by_cases hji : j = i
    · subst hji; exact htcli c hc
    · rw [hps j hji] at hc; exact hP.tcl j c hj hc
  uniq j k c hj hk hhj hhk := by
    by_cases hji : j = i
    · by_cases hki : k = i
      · rw [hji, hki]
      · rw [hps k hki] at hhk; subst hji; exact absurd hhk (huniqi c hhj k hk hki)
    · by_cases hki : k = i
      · rw [hps j hji] at hhj; subst hki; exact absurd hhj (huniqi c hhk j hj hji)
      · rw [hps j hji] at hhj; rw [hps k hki] at hhk; exact hP.uniq j k c hj hk hhj hhk
  rd := hrd
  bufT j hj e he x hn hx := by
    by_cases hji : j = i
    · subst hji; exact hbufi e he x hn hx
    · rw [hbuf j hji] at he; rw [hps j hji]; exact hP.bufT j hj e he x hn hx
  claims := hclaims
  td j hj g hg := by
    by_cases hji : j = i
    · subst hji; exact htdi g hg
    · rw [hbuf j hji] at hg; exact hP.td j hj g hg
  drawn := hdrawn

/-! ## Counting around one thread -/

theorem nJ_next {ps ps' : Nat → Ph} {i : Nat} (hi : i < P.T) (hps : ∀ j, j ≠ i → ps' j = ps j) :
    nJ P ps' + (if i = 0 then 0 else (ps i).jn.toNat) = nJ P ps + (if i = 0 then 0 else (ps' i).jn.toNat) := by
  have := sumTo_upd (f := fun j ↦ if j = 0 then 0 else (ps j).jn.toNat)
    (g := fun j ↦ if j = 0 then 0 else (ps' j).jn.toNat) hi (fun j _ hji ↦ by simp only [hps j hji])
  unfold nJ; omega

theorem nX_next {ps ps' : Nat → Ph} {i : Nat} (hi : i < P.T) (hps : ∀ j, j ≠ i → ps' j = ps j) :
    nX P ps' + (if i = 0 then ((ps 0).d0 P.n).toNat else ((ps i).xs P.n).toNat) =
      nX P ps + (if i = 0 then ((ps' 0).d0 P.n).toNat else ((ps' i).xs P.n).toNat) := by
  have := sumTo_upd (f := fun j ↦ if j = 0 then 0 else ((ps j).xs P.n).toNat)
    (g := fun j ↦ if j = 0 then 0 else ((ps' j).xs P.n).toNat) hi (fun j _ hji ↦ by simp only [hps j hji])
  unfold nX
  by_cases h0 : i = 0
  · subst h0; simp only [↓reduceIte] at this ⊢; omega
  · rw [hps 0 (Ne.symm h0)]; simp only [h0, ↓reduceIte] at this ⊢; omega

end ProverAsm.Threads.Inv.Gen

namespace ProverAsm.Threads.Inv.Gen

variable {P : Site}

theorem upd0 {α : Type} (f : Nat → α) (i : Nat) (v : α) : upd f i v 0 = if i = 0 then v else f 0 := by
  simp [upd, eq_comm]

theorem nJ_w {ps : Nat → Ph} {i : Nat} (hi : i < P.T) (h0 : i ≠ 0) (p' : Ph) :
    nJ P (upd ps i p') + (ps i).jn.toNat = nJ P ps + p'.jn.toNat := by
  have := nJ_next hi (ps' := upd ps i p') (fun j hj ↦ upd_ne ps p' hj)
  simp only [h0, ↓reduceIte, upd_same] at this; exact this

theorem nJ_0 {ps : Nat → Ph} (h0 : 0 < P.T) (p' : Ph) : nJ P (upd ps 0 p') = nJ P ps := by
  have := nJ_next h0 (ps' := upd ps 0 p') (fun j hj ↦ upd_ne ps p' hj)
  simp only [↓reduceIte] at this; omega

theorem nX_w {ps : Nat → Ph} {i : Nat} (hi : i < P.T) (h0 : i ≠ 0) (p' : Ph) :
    nX P (upd ps i p') + ((ps i).xs P.n).toNat = nX P ps + (p'.xs P.n).toNat := by
  have := nX_next hi (ps' := upd ps i p') (fun j hj ↦ upd_ne ps p' hj)
  simp only [h0, ↓reduceIte, upd_same] at this; exact this

theorem nX_0 {ps : Nat → Ph} (h0 : 0 < P.T) (p' : Ph) :
    nX P (upd ps 0 p') + ((ps 0).d0 P.n).toNat = nX P ps + (p'.d0 P.n).toNat := by
  have := nX_next h0 (ps' := upd ps 0 p') (fun j hj ↦ upd_ne ps p' hj)
  simp only [↓reduceIte, upd_same] at this; exact this

/-- `nX` around thread `i`, at phases whose two classes agree. -/
theorem nX_any {ps : Nat → Ph} {i : Nat} (hi : i < P.T) {p' : Ph} (h1 : (ps i).xs P.n = (ps i).d0 P.n)
    (h2 : p'.xs P.n = p'.d0 P.n) : nX P (upd ps i p') + ((ps i).xs P.n).toNat = nX P ps + (p'.xs P.n).toNat := by
  by_cases h0 : i = 0
  · subst h0; rw [h1, h2]; exact nX_0 hi p'
  · exact nX_w hi h0 p'

theorem nJ_any {ps : Nat → Ph} {i : Nat} (hi : i < P.T) {p' : Ph} (h : (ps i).jn = p'.jn) :
    nJ P (upd ps i p') = nJ P ps := by
  by_cases h0 : i = 0
  · subst h0; exact nJ_0 hi p'
  · have := nJ_w (ps := ps) hi h0 p'; rw [h] at this; omega

end ProverAsm.Threads.Inv.Gen
