module

public import ProverX64V3Clmul.Whir.FnWalk.Kit
public import ProverAsm.Runtime.Word

/-!
# `FnWalk`: a call of a function with its own contract, and a walk that goes on from new memory

- `callL`: a call at a cut without own regions. The callee writes only the caller's own bytes and the stack below the frame; `res` gives registers of its result
  a ghost. What the callee does to the own bytes is the caller's to say.
- `rebase`: the same cut for another call `x'`, entered at the memory that the cut has now, or at other memory that agrees on what the cut knows: a claim whose
  segments end at calls of the allocator walks each segment as a call of its own.
-/

namespace ProverX64V3Clmul.Whir.FnWalk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Whir.ChunkWalk (toNat_sub toNat_off noH)

@[expose] public section

/-- **The check of the call**, from the walk's state `S` at the call to the cut `B` after it. -/
def callOk (L : Lay) (res : List (Reg64 × Nat)) (A B : Cut2) (S : SState) : Bool :=
  callOk2 [] res [] A B A.rs.length S [(0, 0, L.F)] [] [] && covered [] (exOf res []) A B (0, 0, L.F) && res.all fun q ↦ Nat.ble L.N q.2

/-- A word without a load: memory has no part in it. -/
def flat : Sym → Bool
  | .var _ | .lit _ | .ptr _ _ | .label _ => true
  | .bin _ _ a b => flat a && flat b
  | .un _ _ a => flat a
  | _ => false

/-- **What a cut asks of itself to go on from new memory**: no load in its registers and words, each word in its region and off the frame's lowest `8` bytes. -/
def baseOk (L : Lay) (B : Cut2) : Bool :=
  Nat.ble 8 L.F && (B.regs.all fun p ↦ flat p.2 && B.S.reg p.1 == some p.2) && (B.words.all fun w ↦ flat w.v && decide (w.off + w.n ≤ (B.rs.getD w.r (0, 0)).2) && (w.r != 0 || decide (8 ≤ w.off))) &&
    B.vregs.isEmpty && B.aliases.isEmpty && B.bounds.isEmpty && B.words.contains ⟨0, L.F, 8, .var 16⟩

end

public section

theorem flat_eval [Kraken.Labels] {e e' : Env} (hv : e.vars = e'.vars) (hg : e.regions = e'.regions) :
    ∀ {s : Sym}, flat s = true → s.eval e = s.eval e'
  | .var _, _ => by simp only [Sym.eval, hv]
  | .lit _, _ => rfl
  | .ptr _ _, _ => by simp only [Sym.eval, Env.base, hg]
  | .label _, _ => rfl
  | .bin _ _ a b, h => by
    rw [flat, Bool.and_eq_true] at h
    simp only [Sym.eval, flat_eval hv hg h.1, flat_eval hv hg h.2]
  | .un _ _ a, h => by
    rw [flat] at h
    simp only [Sym.eval, flat_eval hv hg h]

variable [Host] {x x' : Fx} {L : Lay} {k : Nat} {A B : Cut2} {rx : List (Nat × Nat)} {G : Nat → BitVec 64} {P M : (Nat → BitVec 64) → DataMem → Prop}
  {g : Nat → BitVec 64} {st st1 st2 : MachineState}

/-- **The return address is as at the entry**, at a cut that knows its slot. -/
theorem retSlot (h : Ok L.F x) (hA : At2 k x.m0 L.F (x.Out L.F) noH B (PB x L.N G P) g st) (hsB : Shape L [] [] B) (hw : ⟨0, L.F, 8, .var 16⟩ ∈ B.words) {q : BitVec 64}
    (h1 : scratchRet x.m0 x.S q) (h2 : ¬ scratch x.m0 x.S q) : st.data.dmem.get? q = x.m0.dmem.get? q := by
  have hr := h.rsp
  have q1 := (h.scrR q).1 h1
  rw [h.scr] at h2
  obtain ⟨i, hi, rfl⟩ := addr_of_range (b := rspOf x.m0) (n := 8) (a := q) (by omega) (by omega)
  have hb0 : (B.envAt k g st.data).regions[0]? = some (g 17, L.F + 8) := by
    show (B.regions g)[0]? = _
    rw [Cut.regions_get, hsB.rs]; rfl
  have e1 := hA.m.known _ hw i hi
  rw [Env.base_eq (env := B.envAt k g st.data) hb0, ← add_ofNat_add, hA.fixed.base] at e1
  have hm : Mapped x.m0.dmem (rspOf x.m0) 8 := fun i hi ↦ by
    have := h.frameMap hA.fixed (i := L.F + i) (by omega)
    rwa [← add_ofNat_add, hA.fixed.base] at this
  have hW : WordAt x.m0.dmem (rspOf x.m0) 8 (wordOf x.m0.dmem (rspOf x.m0) 8) := ⟨hm, rfl⟩
  have hv : (BitVec.ofNat 64 (wordOf x.m0.dmem (rspOf x.m0) 8)).toNat = wordOf x.m0.dmem (rspOf x.m0) 8 := ChunkWalk.toNat_ofNat_of (ChunkWalk.word_lt hW)
  have e2 := ChunkWalk.byte_of_word hW hv hi
  exact e1.trans (e2.trans (by rw [← word_of_wordAt hW, ← hA.fixed.ret]; rfl)).symm

/-- **After a call**: `st1` is at the call, `st2` at its return. -/
theorem callL (h : Ok L.F x) (hC : ConOk x L G) (hA : At2 k x.m0 L.F (x.Out L.F) noH A (PB x L.N G P) g st) (hsA : Shape L rx [] A) (hsB : Shape L [] [] B)
    (hx : ∀ p ∈ rx, Reg x.Fix (g p.1) p.2) {S : SState} (hm : Match (A.envAt k g st.data) S st1.data) {res : List (Reg64 × Nat)}
    (hok : callOk L res A B S = true) (hpc : st2.pc = Host.addrOf (k + B.i)) (hsp : rspOf st2.data = rspOf st1.data + 8#64) (hdf : st2.data.df = false)
    (hsv : ∀ r, calleeSaved r = true → st2.data.regs.get64 r = st1.data.regs.get64 r) (hk : Kept st1.data.dmem st2.data.dmem)
    (hs : ∀ q, ¬ x.Own q → ¬ ((rspOf x.m0).toNat - x.S ≤ q.toNat ∧ q.toNat < (g 17).toNat) → st2.data.dmem.get? q = st1.data.dmem.get? q)
    (hal : B.aliases = []) (hbd : B.bounds = [])
    (hM : (∀ q, ¬ scratch x.m0 x.S q → ¬ x.Own q → st2.data.dmem.get? q = st.data.dmem.get? q) → M (gC [] res [] (A.envAt k g st.data) st2.data) st2.data.dmem) :
    At2 k x.m0 L.F (x.Out L.F) noH B (PB x L.N G M) (gC [] res [] (A.envAt k g st.data) st2.data) st2 := by
  simp only [callOk, Bool.and_eq_true] at hok
  obtain ⟨⟨hok, hcv⟩, hres⟩ := hok
  have hP := hA.p
  have hfb := h.fb hA.fixed
  have hlim : writesWithin S [(0, 0, L.F)] = true := by
    have := hok
    unfold callOk2 at this
    simp only [Bool.and_eq_true] at this
    exact this.1.1.1.1.2
  have hsame : ∀ q, ¬ scratch x.m0 x.S q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    hm.sameOutside_within hA.wf hlim q fun hl ↦ hq (h.limF hsA hA.fixed hl)
  have hk0 := hm.kept_ro hA.wf
  have low : ∀ q, ((rspOf x.m0).toNat - x.S ≤ q.toNat ∧ q.toNat < (g 17).toNat) → scratch x.m0 x.S q := fun q hq ↦ (h.scr q).2 (by omega)
  have hsm : ∀ q, ¬ scratch x.m0 x.S q → ¬ x.Own q → st2.data.dmem.get? q = st.data.dmem.get? q := fun q h1 h2 ↦
    (hs q h2 fun hl ↦ h1 (low q hl)).trans (hsame q h1)
  have nS : ∀ q, x.Fix q ∨ x.Own q → ¬ scratch x.m0 x.S q := fun q hq hsc ↦
    have hsc := LibcWitness.scratch_scratchRet hsc
    hq.elim (h.off q hsc).1 (h.off q hsc).2
  have hlow : ∀ j < L.N, gC [] res [] (A.envAt k g st.data) st2.data j = g j := fun j hj ↦ by
    unfold gC
    have : res.find? (fun q ↦ q.2 == j) = none := List.find?_eq_none.mpr fun q hq e ↦ by
      have h1 := Nat.le_of_ble_eq_true (List.all_eq_true.mp hres q hq)
      have h2 : q.2 = j := by simpa using e
      omega
    rw [this]; rfl
  refine At2.call_result (σ := []) (res := res) (resM := []) (H' := noH) (P' := PB x L.N G M) (Qc := fun m m' ↦ m = st1.data ∧ m' = st2.data)
    (Rc := fun q ↦ x.Own q ∨ ((rspOf x.m0).toNat - x.S ≤ q.toNat ∧ q.toNat < (g 17).toNat)) hA hm rfl hok hpc hsp ⟨rfl, rfl⟩ fun st3 ⟨_, e⟩ ↦ ?_
  rw [e]
  have hrs : A.rs.length = (L.ro ++ rx).length + 1 := by rw [hsA.rs]; simp
  have hrl : B.rs.length ≤ A.rs.length := by rw [hrs, hsB.rs]; simp
  refine ⟨⟨fun q hq ↦ hs q (fun h1 ↦ hq (.inr (.inl (.inl h1)))) fun h1 ↦ hq (.inr (.inl (.inr h1))), fun q hq ↦ .inl (hq.imp_right fun h1 ↦ ⟨h1.1, by omega⟩),
    fun r' bb n' hb i hi hq ↦ ?_, hk, hsv⟩, fun c hc ↦ absurd hc List.not_mem_nil, ?_, fun q hq ↦ by (rw [hal] at hq; cases hq), fun q hq ↦ by (rw [hbd] at hq; cases hq),
    fun q hq ↦ ?_, ⟨hdf, fun j h1 h2 ↦ (hlow j h2).trans (hP.con j h1 h2), fun q hq ↦ (hsm q (nS q (.inl hq)) (h.apart q hq)).trans (hP.fix q hq),
      fun q hq ↦ hk q (hk0 q (hP.map q hq)), fun q h1 h2 ↦ (hsm q (fun hsc ↦ h2 (LibcWitness.scratch_scratchRet hsc)) h1).trans (hP.off q h1 h2), hM hsm⟩⟩
  · rcases hsA.regions (g := g) hb with ⟨-, -, -, rfl, rfl⟩ | ⟨-, -, -, p', hp', rfl, rfl⟩ | ⟨j, p', -, -, -, hp', -⟩
    · have h1 := h.frameB hA.fixed hi
      rcases hq with hq | hq
      · exact (h.off _ h1.1).2 hq
      · omega
    · have hR := ((regs_of hC hP.con hx (own := []) ⟨by simp, .nil⟩).ro p' hp').2.2 i hi
      rcases hq with hq | hq
      · exact h.apart _ hR hq
      · exact (h.off _ ((h.scrR _).2 (by omega))).1 hR
    · cases hp'
  · intro r hr1 bb n' hb
    have := regions_lt hb
    omega
  · rcases hq with hq | hq
    · rw [hsA.dirty] at hq
      exact .inl (covered_all (gC_gok [] res [] _ _) (l := [(0, 0, L.F), (0, 0, L.F)]) (by simp [hcv]) hq)
    · exact hq.elim

/-- **The same cut, for the call `x'`** entered at the memory `d`, which agrees with the cut's on the frame off its lowest `8` bytes and on `x'`'s `Fix`. -/
theorem rebase (h' : Ok L.F x') (hC' : ConOk x' L G) (hA : At2 k x.m0 L.F (x.Out L.F) noH B (PB x L.N G P) g st) (hsB : Shape L [] [] B)
    (hb : baseOk L B = true)
    (hlab : ∀ p ∈ B.labels, (B.envAt k g st.data).base p.2 = (Kraken.Labels.label! p.1).toBitVec) {d : DataMem} (hm0 : x'.m0 = { x.m0 with dmem := d })
    (hfr : ∀ i < L.F + 8, 8 ≤ i → d.get? (g 17 + BitVec.ofNat 64 i) = st.data.dmem.get? (g 17 + BitVec.ofNat 64 i))
    (hfx : ∀ q, x'.Fix q → d.get? q = st.data.dmem.get? q) (hM : M g d) :
    At2 k x'.m0 L.F (x'.Out L.F) noH B (PB x' L.N G M) g ⟨{ st.data with dmem := d }, st.pc⟩ := by
  simp only [baseOk, Bool.and_eq_true, List.isEmpty_iff] at hb
  obtain ⟨⟨⟨⟨⟨⟨b0, b1⟩, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩ := hb
  have b0 := Nat.le_of_ble_eq_true b0
  have hP := hA.p
  have hr0 : rspOf x'.m0 = rspOf x.m0 := by rw [hm0]; rfl
  have hb0 : (B.envAt k g st.data).regions[0]? = some (g 17, L.F + 8) := by
    show (B.regions g)[0]? = _
    rw [Cut.regions_get, hsB.rs]; rfl
  -- the cut's words are as they were
  have hwr : ∀ w ∈ B.words, ∀ i < w.n, d.get? ((B.envAt k g st.data).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (byteOf (w.v.eval (B.envAt k g st.data)) i) := fun w hw i hi ↦ by
    have h1 := List.all_eq_true.mp b2 w hw
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq] at h1
    obtain ⟨⟨-, h2⟩, h3⟩ := h1
    rw [← hA.m.known w hw i hi]
    have hlt : w.r < B.rs.length := by
      refine Nat.lt_of_not_le fun hc ↦ ?_
      rw [List.getD_eq_default _ _ hc] at h2
      have : w.off + w.n ≤ 0 := h2
      omega
    have hget : (B.regions g)[w.r]? = some (g (B.rs.getD w.r (0, 0)).1, (B.rs.getD w.r (0, 0)).2) := by
      rw [Cut.regions_get, List.getElem?_eq_getElem hlt, List.getD_eq_getElem _ _ hlt]; rfl
    rw [Env.base_eq (env := B.envAt k g st.data) hget]
    rcases hsB.regions hget with ⟨h0, -, -, e1, e2⟩ | ⟨-, -, -, p, hp, e1, e2⟩ | ⟨j, p, -, -, -, hp, -⟩
    · rw [e1]
      exact hfr _ (by omega) (by rcases h3 with h3 | h3 <;> omega)
    · rw [e1]
      exact hfx _ ((regs_of hC' hP.con (rx := []) (by simp) (own := []) ⟨by simp, .nil⟩).ro p hp |>.2.2 _ (by omega))
    · cases hp
  have h16 : g 16 = word d (rspOf x.m0) := by
    have hW : WordAt d (rspOf x.m0) 8 (g 16).toNat := ChunkWalk.wordAt_of_bytes fun i hi ↦ by
      have h1 := hwr ⟨0, L.F, 8, .var 16⟩ (by simpa using b6) i hi
      rw [Env.base_eq (env := B.envAt k g st.data) hb0] at h1
      rw [← hA.fixed.base, add_ofNat_add, h1]; rfl
    rw [word_of_wordAt hW]; exact (ChunkWalk.ofNat_toNat _).symm
  have hf : Fixed x'.m0 L.F g := ⟨fun r ↦ (hA.fixed.regs r).trans (by rw [hm0]), by rw [hr0, h16, hm0], hA.fixed.base.trans hr0.symm⟩
  have hreg : Regs x' L [] [] g := regs_of hC' hP.con (by simp) ⟨by simp, .nil⟩
  have hmd : x'.m0.dmem = d := by rw [hm0]
  have hfre := hreg.fresh h' hf hsB (d := { st.data with dmem := d }) (fun q hq ↦ by have := h'.fixMap q hq; rwa [hmd] at this)
    (fun q hq ↦ by have := h'.ownMap q hq; rwa [hmd] at this)
  obtain ⟨hwf, hout⟩ := wf_new (k := k) h' hf hsB (fun i hi ↦ by have := h'.frameMap hf hi; rwa [hmd] at this) hfre
  have hborn : B.born = [] := by rw [hsB.born]; rfl
  have hev : ∀ {s : Sym}, flat s = true → s.eval (B.envAt k g { st.data with dmem := d }) = s.eval (B.envAt k g st.data) := fun hs ↦
    flat_eval (e := B.envAt k g { st.data with dmem := d }) (e' := B.envAt k g st.data) rfl rfl hs
  refine ⟨hA.pc, hf, hwf, Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) hlab (by rw [b4]; simp) (by rw [b3]; simp) (by rw [b5]; simp),
    by rw [hmd]; exact Kept.refl _, by rw [hmd]; exact SameOutside.refl _ _, hout, by rw [hborn]; simp, ⟨hP.df, hP.con, fun q _ ↦ by rw [hmd], fun q hq ↦ ?_, fun q _ _ ↦ by rw [hmd], hM⟩⟩
  · have h1 := List.all_eq_true.mp b1 p hp
    rw [Bool.and_eq_true, beq_iff_eq] at h1
    exact (hA.m.regs _ _ h1.2).trans (hev h1.1).symm
  · have h1 := List.all_eq_true.mp b2 w hw
    simp only [Bool.and_eq_true] at h1
    exact (hwr w hw i hi).trans (congrArg (fun v ↦ some (byteOf v i)) (hev h1.1.1).symm)
  · have := h'.ownMap q hq; rwa [hmd] at this

end

end ProverX64V3Clmul.Whir.FnWalk
