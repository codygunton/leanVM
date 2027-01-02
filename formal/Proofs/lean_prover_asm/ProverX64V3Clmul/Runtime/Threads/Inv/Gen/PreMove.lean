import ProverX64V3Clmul.Runtime.Threads.Inv.Gen.PubMove

/-!
# Before the publication: every move keeps `Pre`, or publishes

- `pub_start`: **the publication**: thread 0 at the bump, no buffer holding a tracked byte, memory agreeing with
  `V` on the claims' bytes, the counter, `exited` and the entry word `0`: `Pub` with no join yet;
- `pre_move`: a worker's move stays among its free phases (its join needs an open entry word, closed in memory
  until the publication); thread 0's is one of the opening's plain stores (buffered, or on memory with its buffer
  empty: the entry word's then publishes) or a stay.
-/

namespace ProverAsm.Threads.Inv.Gen

open ProverAsm.Threads

variable {L M B G : Type} {A : Arch L M B G} {R : Rd M B} {C : Cls L} {P : Site} {V : M}
  {Prog : Nat → BitVec 64 → L → L → M → (BitVec 64 → Prop) → Prop → Prop} {Hb : Nat → BitVec 64 → Prop} {fl : Prop} {Lo : G → BitVec 64 → Prop} {Post : Nat → M → Prop}

theorem wd_zero {f : BitVec 64 → Option UInt8} {a : BitVec 64} (h : ∀ x, In8 a x → f x = some 0) : wd f a = 0 := by
  have : ∀ k, k ≤ 8 → wdN f a k = 0 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      simp only [wdN]
      rw [ih (by omega), h]
      · simp
      · unfold In8
        rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
        have : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
        omega
  exact this 8 (Nat.le_refl _)

/-- **The publication.** -/
theorem pub_start (hok : P.Ok) {S : Sys L M B G} {ps : Nat → Ph} {ls : Nat → L} (h0 : ps 0 = .bump)
    (hw : ∀ i, 1 ≤ i → i < P.T → (ps i).free) (hg : W R S P.gen = P.G0)
    (hr : ∀ i, 1 ≤ i → i < P.T → ps i ≠ .start → C.rem (ls i) ≤ P.G0)
    (hb : ∀ i < P.T, Off R P.Trk (S.buf i).flatten) (htd : ∀ i < P.T, ∀ g ∈ S.buf i, TD R P.Trk g)
    (hx : Agree R P.X S.mem V) (hc : W R S P.ctr = 0) (he : W R S P.exi = 0) (hn : W R S P.ent = 0) :
    Pub A R C P V Prog Post Hb fl S ps ls (fun _ ↦ 0) := by
  have hps : ∀ i < P.T, ∀ c, ¬ (ps i).holds c := fun i hi c hh ↦ by
    by_cases h : i = 0
    · subst h; rw [h0] at hh; exact hh
    · exact (Ph.free_cls (n := P.n) (hw i (by omega) hi)).2.2.2.1 c hh
  have hJ : nJ P ps = 0 := sumTo_zero fun i hi ↦ by
    split
    · rfl
    · rw [(Ph.free_cls (n := P.n) (hw i (by omega) hi)).2.1]; rfl
  have hs : sumTo (fun _ ↦ 0) P.T = 0 := sumTo_zero fun _ _ ↦ rfl
  have hb1 := hok.b1
  exact {
    p0 := by rw [h0]; rfl
    pw := fun i h1 hi ↦ (Ph.free_cls (n := P.n) (hw i h1 hi)).1
    gen := by rw [hg, h0]; rfl
    rem := fun i h1 hi hs' ↦ by rw [hg]; exact hr i h1 hi hs'
    cap := fun i _ _ ↦ ⟨fun _ ↦ rfl, Nat.zero_le _, fun _ ↦ by show 0 < cap _ _; unfold cap; split <;> omega⟩
    jc0 := rfl
    ent := by rw [hn, hs, h0]; rfl
    bal := by rw [hs, he, hJ]
    wait := fun j h ↦ by rw [h0] at h; cases h
    out := fun h ↦ by rw [h0] at h; cases h
    ctr := by
      rw [hc, he]
      have : P.b ≤ P.b * (0 + nX P ps + 1) := Nat.le_mul_of_pos_right _ (by omega)
      exact ⟨Nat.zero_mod _, by omega⟩
    tick := fun i c hi hh ↦ absurd hh (hps i hi c)
    tcl := fun i c hi hh ↦ absurd (by rw [hh]; rfl) (hps i hi c)
    uniq := fun i _ c hi _ hh ↦ absurd hh (hps i hi c)
    rd := fun x h ↦ hx x (.inl h)
    bufT := fun i hi e he x hn hx' ↦ absurd hx' (hb i hi e he x hn)
    claims := fun c hc' ↦ .inl ⟨by rw [hc]; exact Nat.zero_le _, fun x h ↦ hx x (.inr ⟨c, hc', h⟩),
      fun j hj e he x hn hw' ↦ hb j hj e he x hn (Site.trk_wr hc' hw')⟩
    td := htd
    drawn := fun h ↦ by rw [h0] at h; cases h }

end ProverAsm.Threads.Inv.Gen

namespace ProverAsm.Threads.Inv.Gen

open ProverAsm.Threads

variable {L M B G : Type} {A : Arch L M B G} {R : Rd M B} {C : Cls L} {P : Site} {V : M}
  {Prog : Nat → BitVec 64 → L → L → M → (BitVec 64 → Prop) → Prop → Prop} {Hb : Nat → BitVec 64 → Prop} {fl : Prop} {Lo : G → BitVec 64 → Prop} {Post : Nat → M → Prop}

/-- `Pre` reads memory and the buffers only, and the workers' states. -/
theorem pre_same {S S' : Sys L M B G} {ps : Nat → Ph} {ls ls' : Nat → L} (hm : S'.mem = S.mem)
    (hb : S'.buf = S.buf) (hl : ∀ j, j ≠ 0 → ls' j = ls j) (h : Pre A R C P V S ps ls) : Pre A R C P V S' ps ls' := by
  obtain ⟨m, t, b, g⟩ := S
  obtain ⟨m', t', b', g'⟩ := S'
  simp only at hm hb
  subst hm hb
  exact { h with rem := fun i h1 hi hs ↦ by rw [hl i (by omega)]; exact h.rem i h1 hi hs }

theorem zero_names {a : BitVec 64} {e : B} (h : ZeroSt R a e) : R.Names e a :=
  Classical.byContradiction fun hn ↦ by
    have := h.2.2 a none (by unfold In8; simp)
    rw [lastV_nn hn] at this; cases this

/-- **A worker's move before the publication** stays among its free phases, its remembered generation at most
`G0`. -/
theorem pre_worker (hL : Laws A R) {S S' : Sys L M B G} {ps : Nat → Ph} {ls : Nat → L}
    (hpre : Pre A R C P V S ps ls) {i : Nat} (h0 : i ≠ 0) {s l : L} {g : G} {es : List B}
    (hsd : SD A S S' i s g es) (hq : Q A R P s (S.view A i) es) {p' : Ph} (hp' : p'.free)
    (hr : p' ≠ .start → C.rem l ≤ P.G0) : Pre A R C P V S' (upd ps i p') (upd ls i l) := by
  obtain ⟨hm, hv, hE, hg⟩ := sd_quiet hL hsd hq
  have hw : ∀ a, (∀ x, In8 a x → P.Trk x) → W R S' a = W R S a := fun a ha ↦ W_congr fun x hx ↦ hm x (ha x hx)
  have hb0 : S'.buf 0 = S.buf 0 := hsd.1 0 (Ne.symm h0)
  have hv0 : ∀ a, (∀ x, In8 a x → P.Trk x) → wd (R.byte (S'.view A 0)) a = wd (R.byte (S.view A 0)) a :=
    fun a ha ↦ wd_congr fun x hx ↦ hv 0 x (ha x hx)
  have h00 : upd ps i p' 0 = ps 0 := upd_ne ps p' (Ne.symm h0)
  exact {
    p0 := by rw [h00]; exact hpre.p0
    pw := fun j h1 hj ↦ by
      by_cases hji : j = i
      · subst hji; rw [upd_same]; exact hp'
      · rw [upd_ne ps p' hji]; exact hpre.pw j h1 hj
    gen := by rw [hw _ fun x ↦ Site.trk_gen]; exact hpre.gen
    rem := fun j h1 hj hs ↦ by
      by_cases hji : j = i
      · subst hji; rw [upd_same] at hs ⊢; exact hr hs
      · rw [upd_ne ps p' hji] at hs; rw [upd_ne ls l hji]; exact hpre.rem j h1 hj hs
    closed := by rw [hw _ fun x ↦ Site.trk_ent]; exact hpre.closed
    bw := fun j h1 hj e he x hn hx ↦ hpre.bw j h1 hj e (hE j e he x hn hx) x hn hx
    view := fun x hx ↦ (hv 0 x (.inl hx)).trans (hpre.view x hx)
    vctr := fun h ↦ by rw [hv0 _ fun x ↦ Site.trk_ctr]; exact hpre.vctr (by rwa [h00] at h)
    vexi := fun h ↦ by rw [hv0 _ fun x ↦ Site.trk_exi]; exact hpre.vexi (by rwa [h00] at h)
    ng := by rw [hb0]; exact hpre.ng
    b0 := fun h ↦ by rw [hb0]; exact hpre.b0 (by rwa [h00] at h)
    b1 := fun h ↦ by rw [hb0]; exact hpre.b1 (by rwa [h00] at h)
    td := fun j hj g' hg' ↦ by
      rcases hg j g' hg' with h | h
      · exact hpre.td j hj g' h
      · exact td_off h }

end ProverAsm.Threads.Inv.Gen

namespace ProverAsm.Threads.Inv.Gen

open ProverAsm.Threads

variable {L M B G : Type} {A : Arch L M B G} {R : Rd M B} {C : Cls L} {P : Site} {V : M}
  {Prog : Nat → BitVec 64 → L → L → M → (BitVec 64 → Prop) → Prop → Prop} {Hb : Nat → BitVec 64 → Prop} {fl : Prop} {Lo : G → BitVec 64 → Prop} {Post : Nat → M → Prop}

/-- **One of the opening's plain stores** (`0` to the counter, `exited` or the entry word): buffered, thread 0's
view has the word `0` and its buffer stays fenced, the entry word's store last; on memory (its buffer empty), the
word is `0` in memory, and the entry word's publishes. -/
theorem pre_store (hL : Laws A R) (hok : P.Ok) {S S' : Sys L M B G} {ps : Nat → Ph} {ls : Nat → L}
    (hpre : Pre A R C P V S ps ls) {k : Nat} (hk : k < 3) (hp : ps 0 = .st k) {s l : L} {g : G} {e : B}
    (hsd : SD A S S' 0 s g [e]) (hnow : A.now s g e = true → ∀ x, P.Trk x → ¬ R.Names e x)
    (hz : ZeroSt R (P.stw k) e) :
    Pre A R C P V S' (upd ps 0 (if k = 2 then .bump else .st (k + 1))) (upd ls 0 l) ∨
      Pub A R C P V Prog Post Hb fl S' (upd ps 0 (if k = 2 then .bump else .st (k + 1))) (upd ls 0 l) (fun _ ↦ 0) := by
  have hwd : ∀ x, R.Names e x → P.Trk x ∧ In8 (P.stw k) x := fun x hn ↦
    ⟨.inr (Site.stw_wd (hz.2.1 x hn)), hz.2.1 x hn⟩
  have hnn : A.now s g e = false := by
    cases h : A.now s g e
    · rfl
    · exact absurd (zero_names hz) (hnow h _ (hwd _ (zero_names hz)).1)
  have hview : ∀ x, P.Trk x → R.byte (S'.view A 0) x = lastV (R.bytes e) x (R.byte (S.view A 0) x) :=
    fun x hx ↦ sd_view hL (fun e' he' h ↦ by simp at he'; subst he'; rw [hnn] at h; cases h) hsd hx
  have hheld : A.held s g [e] = [e] := by simp [Arch.held, hnn]
  have hland : A.landed s g [e] = [] := by simp [Arch.landed, hnn]
  -- memory off the stored word, and which words the store leaves
  have hmem : ∀ x, ¬ R.Names e x → R.byte S'.mem x = R.byte S.mem x := fun x hn ↦ by
    rcases hsd.2 with ⟨-, hm, -⟩ | ⟨-, hm, -⟩
    · rw [hm, hland]; rfl
    · rw [hm, byte_view hL]; exact lastV_nn hn _
  have hoff : ∀ a, (∀ x, In8 (P.stw k) x → ¬ In8 a x) → ∀ x, In8 a x → ¬ R.Names e x :=
    fun a ha x hx hn ↦ ha x (hwd x hn).2 hx
  have hW : ∀ a, (∀ x, In8 (P.stw k) x → ¬ In8 a x) → W R S' a = W R S a :=
    fun a ha ↦ W_congr fun x hx ↦ hmem x (hoff a ha x hx)
  have hV : ∀ a, (∀ x, In8 (P.stw k) x → ¬ In8 a x) → (∀ x, In8 a x → P.Trk x) →
      wd (R.byte (S'.view A 0)) a = wd (R.byte (S.view A 0)) a :=
    fun a ha ht ↦ wd_congr fun x hx ↦ by rw [hview x (ht x hx), lastV_nn (hoff a ha x hx)]
  have hV0 : wd (R.byte (S'.view A 0)) (P.stw k) = 0 :=
    wd_zero fun x hx ↦ by rw [hview x (.inr (Site.stw_wd hx))]; exact hz.2.2 x _ hx
  have hgen : ∀ x, In8 (P.stw k) x → ¬ In8 P.gen x := fun x hx ↦ by
    match k, hx with
    | 0, hx => exact (hok.ce x hx).2.2
    | 1, hx => exact (hok.ee x hx).2
    | _ + 2, hx => exact hok.eg x hx
  have hX : ∀ x, P.X x → ¬ R.Names e x := fun x hx hn ↦ hok.wX x (Site.stw_wd (hwd x hn).2) hx
  have hvX : Agree R P.X (S'.view A 0) V := fun x hx ↦ by
    rw [hview x (.inl hx), lastV_nn (hX x hx)]; exact hpre.view x hx
  have hbj : ∀ j, j ≠ 0 → S'.buf j = S.buf j := hsd.1
  have hng : Off R (In8 P.gen) (S'.buf 0).flatten := fun e' he' x hn hx ↦ by
    rcases hsd.2 with ⟨-, -, hb⟩ | ⟨-, -, hb⟩
    · rw [(held_flat hb).1, hheld] at he'
      rcases List.mem_append.mp he' with he' | he'
      · exact hpre.ng e' he' x hn hx
      · simp at he'; subst he'; exact hgen x (hwd x hn).2 hx
    · rw [hb] at he'; cases he'
  have hps : ∀ j, j ≠ 0 → upd ps 0 (if k = 2 then .bump else .st (k + 1)) j = ps j := fun j hj ↦ upd_ne ps _ hj
  have hls : ∀ j, j ≠ 0 → upd ls 0 l j = ls j := fun j hj ↦ upd_ne ls l hj
  have hp' := hpre.b0 (by rw [hp]; simp)
  have hgroups : ∀ j < P.T, ∀ g' ∈ S'.buf j, TD R P.Trk g' := fun j hj g' hg' ↦ by
    by_cases hj0 : j = 0
    · subst hj0
      rcases hsd.2 with ⟨-, -, hb⟩ | ⟨-, -, hb⟩
      · rcases (held_flat hb).2 g' hg' with h | h
        · exact hpre.td 0 hj g' h
        · rw [h, hheld]; exact List.pairwise_singleton _ _
      · rw [hb] at hg'; cases hg'
    · rw [hbj j hj0] at hg'; exact hpre.td j hj g' hg'
  by_cases h2 : k = 2
  · subst h2
    simp only [↓reduceIte]
    rcases hsd.2 with ⟨-, hm, hb⟩ | ⟨hb0, hm, hb⟩
    · -- buffered: the entry word's store waits, last, in thread 0's buffer
      refine .inl {
        p0 := by simp
        pw := fun j h1 hj ↦ by rw [upd_ne ps _ (show j ≠ 0 by omega)]; exact hpre.pw j h1 hj
        gen := by rw [hW _ hgen]; exact hpre.gen
        rem := fun j h1 hj hs ↦ by rw [upd_ne ps _ (show j ≠ 0 by omega)] at hs; rw [upd_ne ls l (show j ≠ 0 by omega)]; exact hpre.rem j h1 hj hs
        closed := by show Closed (wd (R.byte S'.mem) P.ent); rw [hm, hland]; exact hpre.closed
        bw := fun j h1 hj ↦ by rw [hbj j (by omega)]; exact hpre.bw j h1 hj
        view := hvX
        vctr := fun _ ↦ by
          rw [hV _ fun x hx ↦ (hok.ce x · |>.2.1 hx) , hpre.vctr (by rw [hp]; simp)]
          exact fun x ↦ Site.trk_ctr
        vexi := fun _ ↦ by
          rw [hV _ fun x hx ↦ (hok.ee x · |>.1 hx), hpre.vexi (.inl hp)]
          exact fun x ↦ Site.trk_exi
        ng := hng
        b0 := fun h ↦ by simp at h
        b1 := fun _ ↦ ⟨S.buf 0, e, by rw [hheld] at hb; simpa using hb, hz, hp'.1, hp'.2⟩
        td := hgroups }
    · -- on memory: the entry word lands now: the publication
      have hv0 : S.view A 0 = S.mem := by simp [Sys.view, hb0, Arch.view]
      refine .inr (pub_start hok (by simp) (fun j h1 hj ↦ by rw [upd_ne ps _ (show j ≠ 0 by omega)]; exact hpre.pw j h1 hj)
        (by rw [hW _ hgen]; exact hpre.gen)
        (fun j h1 hj hs ↦ by rw [upd_ne ps _ (show j ≠ 0 by omega)] at hs; rw [upd_ne ls l (show j ≠ 0 by omega)]; exact hpre.rem j h1 hj hs)
        (fun j hj ↦ by
          by_cases hj0 : j = 0
          · subst hj0; rw [hb]; intro e' he'; cases he'
          · rw [hbj j hj0]; exact hpre.bw j (by omega) hj)
        hgroups (fun x hx ↦ by rw [hmem x (hX x hx), ← hv0]; exact hpre.view x hx)
        (by rw [hW _ fun x hx ↦ (hok.ce x · |>.2.1 hx), ← hpre.vctr (by rw [hp]; simp), hv0])
        (by rw [hW _ fun x hx ↦ (hok.ee x · |>.1 hx), ← hpre.vexi (.inl hp), hv0])
        (wd_zero fun x hx ↦ by rw [hm, byte_view hL]; exact hz.2.2 x _ hx))
  · have hk2 : k < 2 := by omega
    have hent : ∀ x, In8 (P.stw k) x → ¬ In8 P.ent x := fun x hx ↦ by
      match k, hk2, hx with
      | 0, _, hx => exact (hok.ce x hx).2.1
      | 1, _, hx => exact (hok.ee x hx).1
    simp only [h2, ↓reduceIte]
    refine .inl {
      p0 := .inl ⟨k + 1, by omega, by simp⟩
      pw := fun j h1 hj ↦ by rw [upd_ne ps _ (show j ≠ 0 by omega)]; exact hpre.pw j h1 hj
      gen := by rw [hW _ hgen]; exact hpre.gen
      rem := fun j h1 hj hs ↦ by rw [upd_ne ps _ (show j ≠ 0 by omega)] at hs; rw [upd_ne ls l (show j ≠ 0 by omega)]; exact hpre.rem j h1 hj hs
      closed := by rw [hW _ hent]; exact hpre.closed
      bw := fun j h1 hj ↦ by rw [hbj j (by omega)]; exact hpre.bw j h1 hj
      view := hvX
      vctr := fun _ ↦ by
        match k, hk2, hV0, hp with
        | 0, _, hV0, _ => exact hV0
        | 1, _, _, hp =>
          rw [hV _ fun x hx ↦ (hok.ce x · |>.1 hx) , hpre.vctr (by rw [hp]; simp)]
          exact fun x ↦ Site.trk_ctr
      vexi := fun h ↦ by
        match k, hk2, hV0, h with
        | 1, _, hV0, _ => exact hV0
        | 0, _, _, h => simp at h
      ng := hng
      b0 := fun _ ↦ by
        rcases hsd.2 with ⟨-, -, hb⟩ | ⟨-, -, hb⟩
        · rw [hheld] at hb; simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at hb
          rw [hb]
          refine ⟨fenced_snoc _ _ hp'.1 fun a ha hu ↦ ?_, fun e' he' x hn hx ↦ ?_⟩
          · simp at ha; subst ha; have := hu.1; rw [hz.1.1] at this; cases this
          · simp only [List.flatten_append, List.mem_append, List.flatten_singleton, List.mem_singleton] at he'
            rcases he' with he' | he'
            · exact hp'.2 e' he' x hn hx
            · subst he'; exact hent x (hwd x hn).2 hx
        · rw [hb]; exact ⟨trivial, fun e' he' ↦ by cases he'⟩
      b1 := fun h ↦ by simp at h
      td := hgroups }

end ProverAsm.Threads.Inv.Gen

namespace ProverAsm.Threads.Inv.Gen

open ProverAsm.Threads

variable {L M B G : Type} {A : Arch L M B G} {R : Rd M B} {C : Cls L} {P : Site} {V : M}
  {Prog : Nat → BitVec 64 → L → L → M → (BitVec 64 → Prop) → Prop → Prop} {Hb : Nat → BitVec 64 → Prop} {fl : Prop} {Lo : G → BitVec 64 → Prop} {Post : Nat → M → Prop}
  {Lc Lw : G → Prop}

theorem sd_nil {S S' : Sys L M B G} {i : Nat} {s : L} {g : G} (h : SD A S S' i s g []) :
    S'.mem = S.mem ∧ S'.buf = S.buf := by
  rcases h with ⟨hbj, ⟨-, hm, hb⟩ | ⟨hb0, hm, hb⟩⟩
  · refine ⟨by rw [hm]; rfl, funext fun j ↦ ?_⟩
    by_cases hj : j = i
    · subst hj; rw [hb]; simp [Arch.held]
    · exact hbj j hj
  · refine ⟨by rw [hm]; rfl, funext fun j ↦ ?_⟩
    by_cases hj : j = i
    · subst hj; rw [hb, hb0]
    · exact hbj j hj

/-- **Every move before the publication keeps `Pre`, or publishes.** -/
theorem pre_move (hL : Laws A R) (hok : P.Ok) (hcls : Classified A R C P Lc Lw) {S S' : Sys L M B G} {ps : Nat → Ph}
    {ls : Nat → L} (hpre : Pre A R C P V S ps ls) {i : Nat} (hi : i < P.T) (hph : C.ph (ls i) = some (ps i))
    {tb : BitVec 64} {g0 g : G} {l : L} {es : List B} (hsd : SD A S S' i (ls i) g es)
    (hmv : Moves A tb g0 (ls i, S.view A i) g (l, es)) (hsm : SmAg R C tb (S.view A i) (ls i)) (hro : RoAg R C C.roA (S.view A i))
    (hlcg : Lc g) :
    ∃ p', C.ph l = some p' ∧ (Pre A R C P V S' (upd ps i p') (upd ls i l) ∨
      Pub A R C P V Prog Post Hb fl S' (upd ps i p') (upd ls i l) (fun _ ↦ 0)) := by
  have hev := hcls.ev tb g0 (ls i) (S.view A i) g l es (ps i) hph hsm (hcls.roAg hro) hmv
  have hex : ∀ p', C.ph l = some p' → Pre A R C P V S' (upd ps i p') (upd ls i l) → ∃ p', C.ph l = some p' ∧
      (Pre A R C P V S' (upd ps i p') (upd ls i l) ∨ Pub A R C P V Prog Post Hb fl S' (upd ps i p') (upd ls i l) (fun _ ↦ 0)) :=
    fun p' h hp ↦ ⟨p', h, .inl hp⟩
  by_cases h0 : i = 0
  · subst h0
    -- thread 0: the opening's stores, or a stay
    have hstay : es = [] → C.ph l = some (ps 0) → Pre A R C P V S' (upd ps 0 (ps 0)) (upd ls 0 l) := fun he _ ↦ by
      subst he
      obtain ⟨hm, hb⟩ := sd_nil hsd
      rw [upd_self]; exact pre_same hm hb (fun j hj ↦ upd_ne ls l hj) hpre
    rcases hpre.p0 with ⟨k, hk, hp⟩ | hp <;> rw [hp] at hev hstay
    · obtain ⟨-, ⟨h, he⟩ | ⟨-, h, e, rfl, hz⟩⟩ := hev
      · exact hex _ h (hstay he h)
      · exact ⟨_, h, pre_store hL hok hpre hk hp hsd
          (fun hn x hx hne ↦ hcls.now (ls 0) g e x hlcg (by rw [hph]; simp) hn hne hx) hz⟩
    · obtain ⟨-, ⟨h, he⟩ | ⟨-, hd, -⟩⟩ := hev
      · exact hex _ h (hstay he h)
      · obtain ⟨bb, e, hb, -⟩ := hpre.b1 hp
        rcases hsd.2 with ⟨hnd, -⟩ | ⟨hb0, -⟩
        · exact absurd hd hnd
        · rw [hb] at hb0; simp at hb0
  · -- a worker, free: it stays free, its remembered generation at most `G0`
    have hf := hpre.pw i (by omega) hi
    have hvw : ∀ a, (∀ x, In8 a x → P.Trk x) → wd (R.byte (S.view A i)) a = W R S a := fun a ha ↦
      wd_congr fun x hx ↦ view_off hL (hpre.bw i (by omega) hi) x (ha x hx)
    have hr := hpre.rem i (by omega) hi
    generalize hp : ps i = p at hev hf hr
    cases p with
    | start =>
      obtain ⟨-, hoff, h | ⟨h, hr'⟩ | ⟨h, hr'⟩⟩ := hev
      · exact hex _ h (pre_worker hL hpre h0 hsd (.inl hoff) rfl fun h ↦ absurd rfl h)
      · rw [hvw _ fun x ↦ Site.trk_gen, hpre.gen] at hr'
        exact hex _ h (pre_worker hL hpre h0 hsd (.inl hoff) rfl fun _ ↦ hr')
      · rw [hvw _ fun x ↦ Site.trk_gen, hpre.gen] at hr'
        exact hex _ h (pre_worker hL hpre h0 hsd (.inl hoff) rfl fun _ ↦ Nat.le_of_eq hr')
    | idle =>
      obtain ⟨-, hoff, ⟨h, hr'⟩ | ⟨h, hr', -⟩⟩ := hev
      · exact hex _ h (pre_worker hL hpre h0 hsd (.inl hoff) rfl fun _ ↦ by rw [hr']; exact hr (by simp))
      · rw [hvw _ fun x ↦ Site.trk_gen, hpre.gen] at hr'
        exact hex _ h (pre_worker hL hpre h0 hsd (.inl hoff) rfl fun _ ↦ Nat.le_of_eq hr')
    | gated =>
      obtain ⟨hk, ⟨h | h, hq⟩ | ⟨-, -, hnc, -⟩⟩ := hev
      · exact hex _ h (pre_worker hL hpre h0 hsd hq rfl fun _ ↦ by rw [hk.1]; exact hr (by simp))
      · exact hex _ h (pre_worker hL hpre h0 hsd hq rfl fun _ ↦ by rw [hk.1]; exact hr (by simp))
      · rw [hvw _ fun x ↦ Site.trk_ent] at hnc; exact absurd hpre.closed hnc
    | _ => cases hf

end ProverAsm.Threads.Inv.Gen
