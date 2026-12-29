module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Hints
public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Job
public import ProverX64V3Clmul.Execute.ExecOnce.Steps5
import ProverAsm.Runtime.DispatchRt
import ProverAsm.Heavy

/-!
# `Plan::new`'s dispatch in `execute_once` (x86-64): the job's memory at the site

The closure's environment `eoPlan` is in the frame, its lists in the events' block, their hints in the program, its slots in the chunks' block.

- `EoAgree`: a memory `d` has the bytes that the job reads as they are at the dispatch's head (`244`): the frame from `48(%rsp)` on, the function's
  blocks, the caller's areas.
- `env_mem`: **the job's memory** (`PlanMem`) in such a `d`. `env_rd`: each byte that the claims read is one of the three kinds (`EnvByte`).
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)
open ProverAsm.Model.Execute (RHint)
open ProverX64V3Clmul.Execute.WalkMem (hintTag)
open ProverX64V3Clmul.Execute.SegRun (Fr)
open ProverX64V3Clmul.Execute.ExecOnce

@[expose] public section

/-- The dispatch's tasks: one per `1024` events. -/
abbrev eoTasks (hs : List (Nat × List RHint)) : Nat := (hs.length + 1023) / 1024

/-- **The closure's environment at `tlsC`**, over `h` events: the captures in the frame, the slots at ghost 48, the events at ghost 34. -/
def eoPlan (c : Call) (g : Nat → BitVec 64) (h : Nat) : PlanEnv where
  env := c.fr.base + 600#64
  cap := c.fr.base + 216#64
  outp := c.fr.base + 88#64
  slots := g 48
  lp := c.fr.base + 472#64
  vec := c.fr.base + 152#64
  lists := g 34
  n := h

/-- The function's blocks at the dispatch's head: the chunks', the events', the others `bl`. -/
abbrev eoBlks (g : Nat → BitVec 64) (hs : List (Nat × List RHint)) (bl : List Region) : List Region :=
  chBlk (eoTasks hs) g ++ evBlk hs.length g ++ bl

/-- **The bytes of the head's memory `d0` that `d` still has.** -/
structure EoAgree [Kraken.Labels] (c : Call) (L : List Region) (d0 d : DataMem) : Prop where
  frame : ∀ o, 48 ≤ o → o < 2896 → d.get? (c.fr.base + BitVec.ofNat 64 o) = d0.get? (c.fr.base + BitVec.ofNat 64 o)
  block : ∀ b ∈ L, ∀ q, InRange b.1 b.2 q → d.get? q = d0.get? q
  area : ∀ a n, c.fr.Area a n → ∀ q, InRange a n q → d.get? q = d0.get? q

/-- **What the claims read**: a word of the frame, the events' block, an area of the caller's. -/
def EnvByte [Kraken.Labels] (c : Call) (g : Nat → BitVec 64) (hs : List (Nat × List RHint)) (q : BitVec 64) : Prop :=
  (∃ o, 48 ≤ o ∧ o < 2896 ∧ q = c.fr.base + BitVec.ofNat 64 o) ∨ InRange (g 34) (32 * hs.length) q ∨
    ∃ a n, c.fr.Area a n ∧ GotApart a n ∧ InRange a n q

/-- **The closure's constants at the entry**, areas of the caller's. -/
structure EoPlanRo [Kraken.Labels] (c : Call) : Prop where
  consts : PlanConsts c.m0.dmem
  area : ∀ r ∈ planConstRegions, c.fr.Area r.1 r.2
  got : ∀ r ∈ planConstRegions, GotApart r.1 r.2

/-- **The hints' bytes are in no GOT slot of the runtime.** -/
structure EoGot [Kraken.Labels] (c : Call) (nc : Nat) (hs : List (Nat × List RHint)) (hp : Nat → BitVec 64) : Prop where
  hints : ∀ i (hi : i < (eoLists nc hs).length), GotApart (hp i) (40 * (eoLists nc hs)[i].1.length)
  names : ∀ i (hi : i < (eoLists nc hs).length), ∀ j (hj : j < (eoLists nc hs)[i].1.length), ∀ s, (eoLists nc hs)[i].1[j].streamName = some s →
    ∀ p : BitVec 64, WordAt c.m0.dmem (hp i + BitVec.ofNat 64 (40 * j) + 24#64) 8 p.toNat → GotApart p s.utf8ByteSize

end

public section

section
variable [Kraken.Labels] {c : Call} {g : Nat → BitVec 64} {nc N : Nat} {hs : List (Nat × List RHint)} {ctrl q : BitVec 64} {hp : Nat → BitVec 64}

omit [Kraken.Labels] in
/-- A word at `a'` whose bytes are another's at `a`. -/
theorem wordAt_move {d d' : DataMem} {a a' : BitVec 64} {n v : Nat} (h : WordAt d a n v)
    (he : ∀ i < n, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : WordAt d' a' n v := by
  refine ⟨fun i hi ↦ by rw [he i hi]; exact h.1 i hi, ?_⟩
  rw [← h.2]
  unfold wordOf
  congr 1
  exact List.map_congr_left fun i hi ↦ by rw [he i (List.mem_range.mp hi)]

/-- A byte of an area is not heap at the entry. -/
theorem area_heapish (he : Entry c) {a : BitVec 64} {n : Nat} (ha : c.fr.Area a n) (hq : InRange a n q) : ¬ c.fr.Heapish q := by
  obtain ⟨i, hi, rfl⟩ := at_off hq
  exact fun h ↦ Fr.heapish_not_clean h (he.ok.clean_of_area ha) hi rfl

/-- **The hints' bytes lie in areas of the entry.** -/
theorem hintReads_area (hH : EoHints c nc hs ctrl N hp) (hG : EoGot c nc hs hp) {e : PlanEnv} (h : PlanReads c.m0.dmem e (eoLists nc hs) hp q) :
    InRange e.lists (32 * e.n) q ∨ ∃ a n, c.fr.Area a n ∧ GotApart a n ∧ InRange a n q := by
  rcases h with h | ⟨i, hi, h | ⟨j, hj, a, len, h1, h2, h3, h4⟩⟩
  · exact .inl h
  · refine .inr ⟨_, _, hH.area i hi (Nat.pos_of_ne_zero fun h0 ↦ ?_), hG.hints i hi, h⟩
    rw [h0] at h
    exact absurd h (Nat.not_lt_zero _)
  · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp h3
    obtain ⟨p, hp0, hp8, -, -⟩ := (hH.hint i hi j hj).2 s hs
    have e8 : hp i + BitVec.ofNat 64 (40 * j) + 24#64 + 8#64 = hp i + BitVec.ofNat 64 (40 * j) + 32#64 := addr_add _ 24 8
    rw [e8] at hp8
    have ha : a = p.toNat := h1.2.symm.trans hp0.2
    have hl : len = s.utf8ByteSize := h2.2.symm.trans hp8.2
    rw [ha, hl, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h4
    exact .inr ⟨_, _, hH.names i hi j hj s hs p hp0 (Nat.lt_of_le_of_lt (Nat.zero_le _) h4),
      hG.names i hi j hj s hs p hp0, h4⟩

/-- **From the program's map**, whose bytes `R` are in no GOT slot. -/
theorem EoGot.of_map {R : BitVec 64 → Prop} (hR : ∀ q, R q → GotApart q 1) (h : HintMapAt R c.m0.dmem c.prog hs ctrl N) : EoGot c nc hs (hintPtr c ctrl N) := by
  have got : ∀ {a : BitVec 64} {n : Nat}, ProverAsm.Model.End.ReadsIn R a n → GotApart a n := fun ha l hl i hi hq ↦ by
    obtain ⟨j, hj, e⟩ := at_off hq
    exact hR _ (by rw [e]; exact ha j hj) l hl i hi (ProverAsm.Runtime.inRange_self Nat.one_pos)
  exact
    { hints := forall_lists (P := fun i l ↦ GotApart (hintPtr c ctrl N i) (40 * l.length)) fun i hi ↦ got (hint_vec h hi).2.2.2.1
      names := forall_lists (P := fun i l ↦ ∀ j (hj : j < l.length), ∀ s, l[j].streamName = some s → ∀ p : BitVec 64,
          WordAt c.m0.dmem (hintPtr c ctrl N i + BitVec.ofNat 64 (40 * j) + 24#64) 8 p.toNat → GotApart p s.utf8ByteSize) fun i hi j hj s hs' p hp ↦ by
        obtain ⟨p', hp', -, -, -, hr⟩ := hint_name ((hint_vec h hi).2.2.2.2 j hj) hs'
        have e : p' = p := BitVec.eq_of_toNat_eq (hp'.2.symm.trans hp.2)
        rw [e] at hr
        exact got hr }

end

/-! ## The frame's words -/

section
variable [Host] {k : Nat} {c : Call} {nc : Nat} {hs : List (Nat × List RHint)} {ctrl tb : BitVec 64} {N : Nat} {g : Nat → BitVec 64} {st : MachineState}
  {σc : RtState} {bl : List Region} {hp : Nat → BitVec 64} {q : BitVec 64} {d : DataMem}

/-- **A frame word at `tlsC`.** -/
theorem tls_word (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st) {o : Nat} {v : Sym} (hw : (⟨0, o, 8, v⟩ : Write) ∈ tlsC.words) :
    WordAt st.data.dmem (c.fr.base + BitVec.ofNat 64 o) 8 (v.eval (tlsC.envAt k g st.data)).toNat := by
  have hb0 : (tlsC.envAt k g st.data).base 0 = c.fr.base := Env.base_eq (region0 (B := tlsC) (more := []) rfl hA)
  refine wordAt_of_digits (by have := (v.eval (tlsC.envAt k g st.data)).isLt; simpa using this) fun i hi ↦ ?_
  have h := hA.m.known ⟨0, o, 8, v⟩ hw i hi
  change st.data.dmem.get? ((tlsC.envAt k g st.data).base 0 + BitVec.ofNat 64 (o + i)) = some (Sym.byteOf (v.eval (tlsC.envAt k g st.data)) i) at h
  rw [hb0, ← addr_add] at h
  rw [h, ProverX64V3Clmul.Hints.byteOf_eq']

/-- **The words of the closure's environment** are the frame's at `tlsC`. -/
theorem eoPlan_words (he2 : Entry2 c nc hs ctrl N) (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st) :
    ∀ w ∈ (eoPlan c g hs.length).words, ∃ o, 48 ≤ o ∧ o + 8 ≤ 2896 ∧ w.1 = c.fr.base + BitVec.ofNat 64 o ∧ WordAt st.data.dmem w.1 8 w.2 := by
  have hP : PTls c nc hs ctrl N tb g st.data := hA.p
  have hl := he2.hLt
  have hb0 : (tlsC.envAt k g st.data).base 0 = c.fr.base := Env.base_eq (region0 (B := tlsC) (more := []) rfl hA)
  have hptr : ∀ o : Nat, (Sym.ptr 0 (o : Int)).eval (tlsC.envAt k g st.data) = c.fr.base + BitVec.ofNat 64 o := fun o ↦ by
    show (tlsC.envAt k g st.data).base 0 + BitVec.ofInt 64 (o : Int) = _
    rw [hb0, BitVec.ofInt_natCast]
  have hn : (g 45).toNat = hs.length := by rw [hP.g45, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have e8 : c.fr.base + 216#64 + 8#64 = c.fr.base + BitVec.ofNat 64 224 := addr_add _ 216 8
  have e160 : c.fr.base + 152#64 + 8#64 = c.fr.base + BitVec.ofNat 64 160 := addr_add _ 152 8
  have e168 : c.fr.base + 152#64 + 16#64 = c.fr.base + BitVec.ofNat 64 168 := addr_add _ 152 16
  have hwp : ∀ o o' : Nat, (⟨0, o, 8, .ptr 0 (o' : Int)⟩ : Write) ∈ tlsC.words →
      WordAt st.data.dmem (c.fr.base + BitVec.ofNat 64 o) 8 (c.fr.base + BitVec.ofNat 64 o').toNat := fun o o' hw ↦ by
    have := tls_word hA hw
    rwa [hptr] at this
  intro w hw
  simp only [PlanEnv.words, eoPlan, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨600, by decide, by decide, rfl, hwp 600 216 (by simp [tlsC, tlsWords])⟩
  · exact ⟨216, by decide, by decide, rfl, hwp 216 88 (by simp [tlsC, tlsWords])⟩
  · exact ⟨88, by decide, by decide, rfl, tls_word hA (v := .var 48) (by simp [tlsC, tlsWords])⟩
  · refine ⟨224, by decide, by decide, e8, ?_⟩
    rw [e8]
    exact hwp 224 472 (by simp [tlsC, tlsWords])
  · exact ⟨472, by decide, by decide, rfl, hwp 472 152 (by simp [tlsC, tlsWords])⟩
  · refine ⟨160, by decide, by decide, e160, ?_⟩
    rw [e160]
    exact tls_word hA (v := .var 34) (by simp [tlsC, tlsWords])
  · refine ⟨168, by decide, by decide, e168, ?_⟩
    rw [e168, ← hn]
    exact tls_word hA (v := .var 45) (by simp [tlsC, tlsWords])

/-! ## The function's blocks -/

omit [Host] in
/-- The chunks' block, with a task. -/
theorem mem_chBlk (h : eoTasks hs ≠ 0) : (g 48, 56 * eoTasks hs) ∈ eoBlks g hs bl := by simp [eoBlks, chBlk, h]

omit [Host] in
/-- The events' block, with an event. -/
theorem mem_evBlk (h : hs.length ≠ 0) : (g 34, 32 * hs.length) ∈ eoBlks g hs bl := by simp only [eoBlks, evBlk, ite_eq_right h]; simp

omit [Host] in
/-- A range with a byte is not empty. -/
theorem pos_of_in {a : BitVec 64} {m n : Nat} (h : InRange a (m * n) q) : n ≠ 0 := fun h0 ↦ by
  rw [h0, Nat.mul_zero] at h
  exact absurd h (Nat.not_lt_zero _)

omit [Host] in
/-- A slot's byte is one of the chunks' block. -/
theorem slot_in (h : (eoPlan c g hs.length).Slots 0 (eoPlan c g hs.length).tasks q) : InRange (g 48) (56 * eoTasks hs) q := by
  have h' : InRange (g 48 + BitVec.ofNat 64 (56 * 0)) (56 * (eoTasks hs - 0)) q := h
  rwa [Nat.mul_zero, BitVec.add_zero, Nat.sub_zero] at h'

/-! ## The job's memory -/

/-- **The lists at the head**, in the events' block, their hints in the program. -/
theorem eo_lists (he : Entry c) (he2 : Entry2 c nc hs ctrl N) (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st)
    (hrt : c.fr.RtNow σc (eoBlks g hs bl) st.data) (hH : EoHints c nc hs ctrl N hp) :
    ListsAt st.data.dmem (eoPlan c g hs.length) (eoLists nc hs) hp := by
  have hP : PTls c nc hs ctrl N tb g st.data := hA.p
  have hla := hrt.at'.2.1
  have hlen : (eoLists nc hs).length = hs.length := hmFold_len (Nat.le_refl _)
  have hsame : ∀ {a : BitVec 64} {n : Nat}, c.fr.Area a n → ∀ i < n, st.data.dmem.get? (a + BitVec.ofNat 64 i) = c.m0.dmem.get? (a + BitVec.ofNat 64 i) :=
    fun ha _ hi ↦ area_same he (more := []) rfl rfl hA ha hi
  refine ⟨hlen.symm, ?_, ?_, fun i hi ↦ ?_⟩
  · by_cases h0 : hs.length = 0
    · show NoWrap (g 34) (32 * hs.length)
      unfold NoWrap
      have := (g 34).isLt
      omega
    · exact (hla.2.2 _ ((hrt.live _).2 (.inl (mem_evBlk h0)))).2.1
  · by_cases h0 : hs.length = 0
    · rcases hP.cap with ⟨-, h34, -⟩ | ⟨hne, -⟩
      · show g 34 ≠ 0#64
        rw [h34]
        decide
      · exact absurd (List.length_eq_zero_iff.mp h0) hne
    · exact (hla.2.2 _ ((hrt.live _).2 (.inl (mem_evBlk h0)))).2.2.1
  · obtain ⟨hi', hl2⟩ := eoLists_get hi
    have hli : (eoLists nc hs)[i].1.length = hs[i].2.length := congrArg List.length hl2
    obtain ⟨hb, -⟩ := hP.ev i hi'
    refine ⟨wordAt_move (hH.ptr i hi') fun j hj ↦ ?_, hH.nz i hi', ?_, hH.noWrap i hi, fun j hj ↦ ?_⟩
    · show st.data.dmem.get? (g 34 + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 j) = _
      rw [addr_add, hb j (by omega), addr_add]
    · rw [hli]
      refine wordAt_move (he2.bkt i hi').2.2.2.2.2 fun j hj ↦ ?_
      show st.data.dmem.get? (g 34 + BitVec.ofNat 64 (32 * i) + BitVec.ofNat 64 8 + BitVec.ofNat 64 j) = _
      rw [addr_add (g 34), addr_add, Nat.add_assoc, hb (8 + j) (by omega), addr_add, ← Nat.add_assoc]
      rfl
    · obtain ⟨ht, hnm⟩ := hH.hint i hi j hj
      have hby : ∀ o < 40, st.data.dmem.get? (hp i + BitVec.ofNat 64 (40 * j + o)) = c.m0.dmem.get? (hp i + BitVec.ofNat 64 (40 * j + o)) :=
        fun o ho ↦ hsame (hH.area i hi (by omega)) _ (by omega)
      refine ⟨ht.of_agree fun x hx ↦ ?_, fun s hs' ↦ ?_⟩
      · rw [addr_add]
        exact hby x (by omega)
      · obtain ⟨p, hp0, hp8, hbs, hnw⟩ := hnm s hs'
        have hsz : s.toUTF8.toList.length = s.utf8ByteSize := by rw [ProverAsm.Model.Shim.length_toUTF8_toList]; rfl
        refine ⟨p, hp0.of_agree fun x hx ↦ ?_, hp8.of_agree fun x hx ↦ ?_, fun x hx ↦
          (hsame (hH.names i hi j hj s hs' p hp0 (by omega)) x (by omega)).trans (hbs x hx), hnw⟩
        · rw [addr_add _ (40 * j) 24, addr_add, Nat.add_assoc]
          exact hby (24 + x) (by omega)
        · rw [addr_add _ (40 * j) 24, addr_add _ (40 * j + 24) 8, addr_add, Nat.add_assoc (40 * j + 24), Nat.add_assoc (40 * j)]
          exact hby (24 + (8 + x)) (by omega)

/-- The closure's words, lists and constants at the head are of the three kinds. -/
private theorem head_rd (he : Entry c) (he2 : Entry2 c nc hs ctrl N) (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st)
    (hH : EoHints c nc hs ctrl N hp) (hG : EoGot c nc hs hp) (hro : EoPlanRo c)
    (hq : JobRd st.data.dmem (eoPlan c g hs.length) (eoLists nc hs) hp q) : EnvByte c g hs q := by
  have hsame : ∀ {a : BitVec 64} {n : Nat}, c.fr.Area a n → ∀ q, InRange a n q → c.m0.dmem.get? q = st.data.dmem.get? q := fun ha q hq ↦ by
    obtain ⟨i, hi, rfl⟩ := at_off hq
    exact (area_same he (more := []) rfl rfl hA ha hi).symm
  rcases hq with ⟨w, hw, hq⟩ | hq | ⟨r, hr, hq⟩
  · obtain ⟨o, h1, h2, h3, -⟩ := eoPlan_words he2 hA w hw
    rw [h3] at hq
    obtain ⟨i, hi, rfl⟩ := at_off hq
    exact .inl ⟨o + i, by omega, by omega, addr_add _ _ _⟩
  · rcases hq with hq | ⟨i, hi, hq | hq⟩
    · exact .inr (.inl hq)
    · exact .inr (.inr ⟨_, _, hH.area i hi (Nat.pos_of_ne_zero (pos_of_in hq)), hG.hints i hi, hq⟩)
    · have hR : PlanReads c.m0.dmem (eoPlan c g hs.length) (eoLists nc hs) hp q := by
        obtain ⟨j, hj, a, len, h1, h2, h3, h4⟩ := hq
        have ha := hH.area i hi (by omega)
        have hnw := hH.noWrap i hi
        unfold NoWrap at hnw
        have hw : ∀ {o v : Nat}, o + 8 ≤ 40 → WordAt st.data.dmem (hp i + BitVec.ofNat 64 (40 * j) + BitVec.ofNat 64 o) 8 v →
            WordAt c.m0.dmem (hp i + BitVec.ofNat 64 (40 * j) + BitVec.ofNat 64 o) 8 v := fun ho hw ↦ hw.of_agree fun x hx ↦ by
          rw [addr_add, addr_add]
          exact hsame ha _ (inRange_ofLt (by omega))
        exact .inr ⟨i, hi, .inr ⟨j, hj, a, len, hw (o := 24) (by decide) h1, hw (o := 32) (by decide) h2, h3, h4⟩⟩
      exact (hintReads_area hH hG hR).elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr h)
  · exact .inr (.inr ⟨_, _, hro.area r hr, hro.got r hr, hq⟩)

/-- What `EoAgree` gives of one byte. -/
theorem EoAgree.env (h : EoAgree c (eoBlks g hs bl) st.data.dmem d) (hq : EnvByte c g hs q) : d.get? q = st.data.dmem.get? q := by
  rcases hq with ⟨o, h1, h2, rfl⟩ | hq | ⟨a, n, ha, -, hq⟩
  · exact h.frame o h1 h2
  · exact h.block _ (mem_evBlk (pos_of_in hq)) q hq
  · exact h.area a n ha q hq

/-- **The job's memory at the site**: `d` agrees with the head's on what the job reads; and each byte that the claims read is one of the three kinds. -/
theorem env_mem (he : Entry c) (he2 : Entry2 c nc hs ctrl N) (hA : AtC k c tlsC (PTls c nc hs ctrl N tb) g st)
    (hrt : c.fr.RtNow σc (eoBlks g hs bl) st.data) (hH : EoHints c nc hs ctrl N hp) (hG : EoGot c nc hs hp) (hro : EoPlanRo c)
    (hd : EoAgree c (eoBlks g hs bl) st.data.dmem d) :
    PlanMem d (eoPlan c g hs.length) (eoLists nc hs) hp ∧ ∀ q, JobRd d (eoPlan c g hs.length) (eoLists nc hs) hp q → EnvByte c g hs q := by
  have hL := eo_lists he he2 hA hrt hH
  have h0 : ∀ q, JobRd st.data.dmem (eoPlan c g hs.length) (eoLists nc hs) hp q → EnvByte c g hs q := fun q ↦ head_rd he he2 hA hH hG hro
  have ag : ∀ q, PlanReads st.data.dmem (eoPlan c g hs.length) (eoLists nc hs) hp q → d.get? q = st.data.dmem.get? q := fun q hq ↦
    hd.env (h0 q (.inr (.inl hq)))
  have hn : ∀ q, HintNames d (eoLists nc hs) hp q ↔ HintNames st.data.dmem (eoLists nc hs) hp q := fun q ↦ names_sub hL ag
  have h1 : ∀ q, JobRd d (eoPlan c g hs.length) (eoLists nc hs) hp q → EnvByte c g hs q := fun q hq ↦ by
    refine h0 q (hq.imp_right fun hq ↦ hq.imp_left fun hq ↦ ?_)
    rcases hq with hq | ⟨i, hi, hq | hq⟩
    · exact .inl hq
    · exact .inr ⟨i, hi, .inl hq⟩
    · exact ((hn q).1 ⟨i, hi, hq⟩).reads
  have hla := hrt.at'.2.1
  have hfn : NoWrap c.fr.base (frameSize + 8) := he.ok.frame_clean.1
  have hF : frameSize = 2896 := rfl
  unfold NoWrap at hfn
  refine ⟨⟨fun w hw ↦ ?_, lists_agree hL ag, hH.count, ?_, fun b hb ↦ (hro.area b hb).2.1, ?_, fun q hq ↦ ?_⟩, h1⟩
  · obtain ⟨o, h2, h3, h4, h5⟩ := eoPlan_words he2 hA w hw
    refine ⟨h5.of_agree fun i hi ↦ ?_, ?_⟩
    · rw [h4, addr_add]
      exact hd.frame _ (by omega) (by omega)
    · rw [h4]
      unfold NoWrap
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
  · refine consts_agree hro.consts fun b hb i hi ↦ ?_
    exact (hd.area _ _ (hro.area b hb) _ (inRange_ofLt hi)).trans (area_same he (more := []) rfl rfl hA (hro.area b hb) hi)
  · show NoWrap (g 48) (56 * eoTasks hs)
    by_cases h2 : eoTasks hs = 0
    · rw [h2]
      unfold NoWrap
      have := (g 48).isLt
      omega
    · exact (hla.2.2 _ ((hrt.live _).2 (.inl (mem_chBlk h2)))).2.1
  · have hin := slot_in hq
    have hb : (g 48, 56 * eoTasks hs) ∈ eoBlks g hs bl := mem_chBlk (pos_of_in hin)
    have hheap : c.fr.Heapish q := by
      obtain ⟨i, hi, rfl⟩ := at_off hin
      exact hrt.heapish hb i hi
    refine ⟨fun hr ↦ ?_, fun l hl i hi hx ↦ ?_⟩
    · rcases h1 q hr with ⟨o, h2, h3, rfl⟩ | hx | ⟨a, n, ha, -, hx⟩
      · exact Fr.heapish_not_clean hheap he.ok.frame_clean (show o < frameSize + 8 by omega) rfl
      · refine live_not_both hla ((hrt.live _).2 (.inl hb)) ((hrt.live _).2 (.inl (mem_evBlk (pos_of_in hx)))) (fun e ↦ ?_) hin hx
        have e2 : 56 * eoTasks hs = 32 * hs.length := congrArg Prod.snd e
        have := pos_of_in hx
        unfold eoTasks at e2
        omega
      · exact area_heapish he ha hx hheap
    · refine hrt.at'.2.2.2.1 (g 48, 56 * eoTasks hs) ((hrt.live _).2 (.inl hb)) l hl i hi ?_
      show InRange (g 48) (56 * eoTasks hs) _
      rw [inRange_one hx]
      exact hin

end

end

#guard_axioms env_mem

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob
