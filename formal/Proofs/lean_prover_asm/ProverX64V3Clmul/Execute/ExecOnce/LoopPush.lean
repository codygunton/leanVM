module

public import ProverX64V3Clmul.Execute.ExecOnce.LoopMid
public import ProverX64V3Clmul.Execute.ExecOnce.LoopSrch
import ProverX64V3Clmul.Execute.ExecOnce.Steps4
import ProverAsm.Runtime.DispatchRt
import ProverAsm.Runtime.Word
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): a new name's `Stream` (632 or 687 to 697)

- `slot_off`, `lim_range`: a slot of a buffer against the buffer's other bytes;
- `grown_s`, `grown_p`: the state after `grow_one` on `streams` or `pops`;
- `EntOk`: the entries the search found, or none;
- `At697`: room for one more stream, its slot (ghost 140), its entries (139, 138);
- `grow_s`: `streams`' `grow_one`, to 695; `push_edge`: into 697; `end_step`: from the search's end to 697.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement (AtAllocFailure)
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr)
open ProverX64V3Clmul.Execute.SegRun (Fr)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)

@[expose] public section

/-- **The entries of the name `s`** as the search leaves them: none (a null pointer), or its first entry's. -/
def EntOk (c : Call) (we : Nat → BitVec 64 × Nat) (s : String) (a : BitVec 64) (b : Nat) : Prop :=
  (s ∉ c.names ∧ a = 0) ∨
    ∃ i, c.names[i]? = some s ∧ (∀ j < i, c.names[j]? ≠ some s) ∧ a = (we i).1 ∧ b = (we i).2

/-- **At 697**: room for one more stream; the buffers `h'` hold the streams `ss` and the pops `ps`. -/
def At697 [Host] (k : Nat) (c : Call) (D : BitVec 64 → Prop) (g0 g1 : Nat → BitVec 64) (bl0 : List Region)
    (M0 : DataMem → Prop) (e p : BitVec 64) (s : String) (v : Nat) (ss : List StrE) (ps : List Nat)
    (tm : String → Option Nat) (we : Nat → BitVec 64 × Nat) (st : MachineState) : Prop :=
  ∃ (h : StrHdr) (g : Nat → BitVec 64), MidOk c bl0 M0 h ss.length ps.length tm ∧ ss.length < h.s.cap.toNat ∧
    EntOk c we s (g 139) (g 138).toNat ∧ g 140 = h.s.ptr + BitVec.ofNat 64 (40 * ss.length) ∧
    AtMid k c D c697 g0 g1 bl0 M0 e p s v h ss ps g st

end

public section

/-- The new `Stream`'s address: `40` bytes a stream. -/
theorem strA_eval [Kraken.Labels] {E : Env} :
    strA.eval E = E.vars 57 + BitVec.ofNat 64 (40 * (E.vars 58).toNat) := by
  simp only [strA, Sym.eval, BinOp.apply, low_W64, ext_W64]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  simp only [Nat.add_mod_mod, Nat.mod_mul_mod, Nat.mul_mod_mod]
  rw [show ∀ x : Nat, (x + x * 4) * 8 = 40 * x from fun x => by omega]

/-- Byte `i` of a buffer is off the slot `[o, o + n)`. -/
theorem slot_off {x : BitVec 64} {N o n i : Nat} (hnw : NoWrap x N) (ho : o + n ≤ N) (hi : i < N)
    (h : i < o ∨ o + n ≤ i) : ¬ InRange (x + BitVec.ofNat 64 o) n (x + BitVec.ofNat 64 i) := by
  unfold NoWrap at hnw
  by_cases h0 : n = 0
  · subst h0
    exact fun h ↦ absurd h (Nat.not_lt_zero _)
  · have h1 : (x + BitVec.ofNat 64 o).toNat = x.toNat + o := toNat_add_ofNat _ _ (by omega)
    have h2 : (x + BitVec.ofNat 64 i).toNat = x.toNat + i := toNat_add_ofNat _ _ (by omega)
    rw [inRange_iff (by rw [h1]; omega), h1, h2]
    omega

/-- A slot's byte is the buffer's. -/
theorem slot_sub {x a : BitVec 64} {N o n : Nat} (ho : o + n ≤ N) (h : InRange (x + BitVec.ofNat 64 o) n a) :
    InRange x N a := by
  obtain ⟨j, hj, rfl⟩ := SegRun.inRange_addr h
  rw [addr_add]
  exact ProverX64V3Clmul.Hints.inRange_off0 (by omega)

/-- What a leaf may write in a window that starts a region. -/
theorem lim_range {E : Env} {r : Nat} {b : BitVec 64} {sz n : Nat} (hr : E.regions[r]? = some (b, sz))
    (hnw : NoWrap b n) {a : BitVec 64} (h : InLim E [(r, 0, n)] a) : InRange b n a := by
  obtain ⟨q, hq, b', sz', hb, h1, h2⟩ := h
  obtain rfl := List.mem_singleton.mp hq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hr.symm.trans hb))
  dsimp only at h1 h2
  rw [inRange_iff hnw]
  omega

section
variable [Host] {c : Call} {bl0 : List Region} {M0 : DataMem → Prop} {h : StrHdr} {ss : List StrE}
  {ps : List Nat} {tm : String → Option Nat} {d1 d2 : MachineData} {nS nP : Nat}

/-- **The state after `streams`' `grow_one`.** -/
theorem grown_s (hO : MidOk c bl0 M0 h ss.length ps.length tm) (hM : StrM c M0 h ss ps d1.dmem) {x' : VecHdr}
    (hG : GrewTo c (h.p.block 8 ++ (HashTable.block 24 h.ctrl h.t.mask ++ bl0)) h.s x' 40 88 d1 d2) :
    MidOk c bl0 M0 { h with s := x' } ss.length ps.length tm ∧ StrM c M0 { h with s := x' } ss ps d2.dmem ∧
      ∃ σ'', c.fr.RtNow σ'' (({ h with s := x' } : StrHdr).blocks ++ bl0) d2 := by
  have hle := hO.sLe
  have hmore := hG.more
  obtain ⟨σ'', hrt⟩ := hG.rt
  refine ⟨{ hO with
      sLe := by show _ ≤ x'.cap.toNat; omega
      sLt := hG.lt
      nd := (perm_s (h := { h with s := x' }) (bl0 := bl0)).nodup_iff.mpr hG.nd },
    ⟨hO.held _ _ (fun a ha ↦ hG.same a (ha.mono fun _ hX ↦ List.mem_append_right _ (List.mem_append_right _ hX))) hM.1,
      strs_move hM.2.str (fun i hi ↦ hG.bytes i (by omega)) fun b n hb i hi ↦ hG.same _ (held_area hb i hi),
      (pops_held hO.pLe).mono (fun _ hX ↦ List.mem_append_left _ hX) _ _ hG.same hM.2.pop,
      (tab_held hO.rep (fun h0 ↦ absurd h0 hO.mask) hO.key).mono
        (fun _ hX ↦ List.mem_append_right _ (List.mem_append_left _ hX)) _ _ hG.same hM.2.tab⟩,
    σ'', rtNow_mem hrt fun b ↦ (perm_s (h := { h with s := x' }) (bl0 := bl0)).mem_iff⟩

/-- **The state after `pops`' `grow_one`.** -/
theorem grown_p (hO : MidOk c bl0 M0 h ss.length ps.length tm) (hM : StrM c M0 h ss ps d1.dmem) {x' : VecHdr}
    (hG : GrewTo c (h.s.block 40 ++ (HashTable.block 24 h.ctrl h.t.mask ++ bl0)) h.p x' 8 600 d1 d2) :
    MidOk c bl0 M0 { h with p := x' } ss.length ps.length tm ∧ StrM c M0 { h with p := x' } ss ps d2.dmem ∧
      ∃ σ'', c.fr.RtNow σ'' (({ h with p := x' } : StrHdr).blocks ++ bl0) d2 := by
  have hle := hO.pLe
  have hmore := hG.more
  obtain ⟨σ'', hrt⟩ := hG.rt
  refine ⟨{ hO with
      pLe := by show _ ≤ x'.cap.toNat; omega
      pLt := hG.lt
      nd := (perm_p (h := { h with p := x' }) (bl0 := bl0)).nodup_iff.mpr hG.nd },
    ⟨hO.held _ _ (fun a ha ↦ hG.same a (ha.mono fun _ hX ↦ List.mem_append_right _ (List.mem_append_right _ hX))) hM.1,
      (strs_held hO.sLe).mono (fun _ hX ↦ List.mem_append_left _ hX) _ _ hG.same hM.2.str,
      pops_move hM.2.pop fun i hi ↦ hG.bytes i (by omega),
      (tab_held hO.rep (fun h0 ↦ absurd h0 hO.mask) hO.key).mono
        (fun _ hX ↦ List.mem_append_right _ (List.mem_append_left _ hX)) _ _ hG.same hM.2.tab⟩,
    σ'', rtNow_mem hrt fun b ↦ (perm_p (h := { h with p := x' }) (bl0 := bl0)).mem_iff⟩

variable {k : Nat} {D : BitVec 64 → Prop} {g0 g1 g : Nat → BitVec 64} {st st' : MachineState} {e p : BitVec 64}
  {s : String} {v : Nat} {we : Nat → BitVec 64 × Nat}

/-- **A leaf that writes the frame alone** between the pushes. -/
theorem AtMid.edge (he : Entry c) (hO : MidOk c bl0 M0 h ss.length ps.length tm) {A B : Cut2}
    {mA mB : List (Nat × Nat)} (hrsA : A.rs = rs2 ++ mA) (hrsB : B.rs = rs2 ++ mB) (hdA : A.dirty = lim0)
    (hdB : B.dirty = lim0) (hbA : A.bounds = frameAl) (hbB : B.bounds = frameAl) {σ : List (Nat × Sym)}
    (hσ : (σ.all fun q ↦ decide (124 ≤ q.1 ∧ q.1 ≠ 156)) = true) {S : SState}
    (hk : edgeOk2 σ A B 12 S lim0 = true) (hA : AtMid k c D A g0 g1 bl0 M0 e p s v h ss ps g st)
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    (hfr : ∀ σ', c.fr.RtNow σ' (h.blocks ++ bl0) st'.data →
      Fresh2 c.m0 st'.data c.fr.Out B (gOf σ (A.envAt k g st.data)) 12)
    (hal : ∀ q ∈ B.aliases, q.1.eval (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
      (B.envAt k (gOf σ (A.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2) :
    AtMid k c D B g0 g1 bl0 M0 e p s v h ss ps (gOf σ (A.envAt k g st.data)) st' := by
  have hall : ∀ q ∈ σ, 124 ≤ q.1 ∧ q.1 ≠ 156 := fun q hq ↦ of_decide_eq_true (List.all_eq_true.mp hσ q hq)
  have hlow : ∀ j < 124, gOf σ (A.envAt k g st.data) j = g j := fun j hj ↦
    gOf_below (n := 124) (fun q hq ↦ (hall q hq).1) hj
  exact ⟨hA.new.of fun i hi _ ↦ hlow i hi, hA.mid.of fun i _ hi ↦ hlow i (by omega),
    edge_D he hrsA hrsB hdA hdB hbA hbB
      (List.all_eq_true.mpr fun q hq ↦ decide_eq_true (by have := hall q hq; omega)) hk hA.at' hA.at'.p
      (hO.heldM rfl rfl) hm hpc (fun hL _ ↦ by obtain ⟨σ', hrt⟩ := hL.rt; exact hfr σ' hrt) hal⟩

omit [Host] in
/-- **The new stream's slot** in `streams`' block. -/
theorem str_slot (hlt : ss.length < h.s.cap.toNat) :
    (h.s.ptr, 40 * h.s.cap.toNat) ∈ h.blocks ++ bl0 ∧ 40 * ss.length + 40 ≤ 40 * h.s.cap.toNat := by
  refine ⟨mem_s ?_, by omega⟩
  rw [vec_block (n := h.s.cap.toNat) (by omega) (Nat.le_refl _)]
  exact List.mem_singleton_self _

/-- **Into 697**, by a leaf that writes the frame alone, with room for the stream. -/
theorem push_edge (he : Entry c) (hl : EoLabs c) (hO : MidOk c bl0 M0 h ss.length ps.length tm)
    (hlt : ss.length < h.s.cap.toNat) {A : Cut2} {mA : List (Nat × Nat)} (hrsA : A.rs = rs2 ++ mA)
    (hlb : A.labels = labels2) (hdA : A.dirty = lim0) (hbA : A.bounds = frameAl) {σ : List (Nat × Sym)}
    (hσ : (σ.all fun q ↦ decide (124 ≤ q.1 ∧ q.1 ≠ 156)) = true) (h140 : σ.lookup 140 = some strNew) {S : SState}
    (hk : edgeOk2 σ A c697 12 S lim0 = true) (hA : AtMid k c D A g0 g1 bl0 M0 e p s v h ss ps g st)
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + c697.i))
    (hen : EntOk c we s (gOf σ (A.envAt k g st.data) 139) (gOf σ (A.envAt k g st.data) 138).toNat) :
    At697 k c D g0 g1 bl0 M0 e p s v ss ps tm we st' := by
  have hs32 := hO.s32
  have hval : strNew.eval (A.envAt k g st.data) = h.s.ptr + BitVec.ofNat 64 (40 * ss.length) := by
    refine (strA_eval (E := A.envAt k g st.data)).trans ?_
    show g 57 + BitVec.ofNat 64 (40 * (g 58).toNat) = _
    rw [hA.mid.g57, hA.mid.g58, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have h140' : gOf σ (A.envAt k g st.data) 140 = h.s.ptr + BitVec.ofNat 64 (40 * ss.length) := (gOf_at h140).trans hval
  have hlow : ∀ j < 124, gOf σ (A.envAt k g st.data) j = g j := fun j hj ↦
    gOf_below (n := 124) (fun q hq ↦ (of_decide_eq_true (List.all_eq_true.mp hσ q hq)).1) hj
  obtain ⟨hX, hle⟩ := str_slot (bl0 := bl0) hlt
  refine ⟨h, _, hO, hlt, hen, h140', hA.edge he hO (B := c697) (mB := [(140, 40)]) hrsA rfl hdA rfl hbA rfl hσ hk hm hpc
    (fun σ' hrt ↦ ?_) fun q hq ↦ ?_⟩
  · obtain ⟨w1, w2, w3, -⟩ := slot_heap hrt hX (o := 40 * ss.length) (n := 40) hle (by decide)
    refine fresh_blk he hl (A := A) (B := c697) hrsA hlb hA.at' (w := 140) (n := 40) rfl rfl (fun q hq ↦ ?_) (by decide)
      (by rw [h140']; exact w1) (by rw [h140']; exact w2) (by rw [h140']; exact w3)
    by_cases h156 : q.1 = 156
    · rw [h156]
      exact gOf_off (List.lookup_eq_none_iff.mpr fun q' hq' ↦ by
        have := (of_decide_eq_true (List.all_eq_true.mp hσ q' hq')).2
        simp only [bne_iff_ne, ne_eq]
        exact fun h ↦ this h.symm)
    · exact hlow _ ((by decide : ∀ q ∈ rs2, q.1 ≠ 156 → q.1 < 124) q hq h156)
  · have e57 := hlow 57 (by decide)
    have e58 := hlow 58 (by decide)
    have ha : strA.eval (c697.envAt k (gOf σ (A.envAt k g st.data)) st'.data) =
        gOf σ (A.envAt k g st.data) 140 := by
      refine (strA_eval (E := c697.envAt k (gOf σ (A.envAt k g st.data)) st'.data)).trans ?_
      show gOf σ (A.envAt k g st.data) 57 + BitVec.ofNat 64 (40 * (gOf σ (A.envAt k g st.data) 58).toNat) = _
      rw [e57, e58, hA.mid.g57, hA.mid.g58, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), h140']
    simp only [c697, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ha.trans (BitVec.add_zero _).symm
    · refine Eq.trans ?_ (ha.trans (BitVec.add_zero _).symm)
      show BinOp.apply .add .W64 _ _ = BinOp.apply .add .W64 _ _
      simp only [BinOp.apply, low_W64, ext_W64]
      exact BitVec.add_comm _ _

/-- The buffer is full. -/
theorem full_eval {E : Env} {i j n : Nat} {cap : BitVec 64} (hi : E.vars i = BitVec.ofNat 64 n) (hj : E.vars j = cap)
    (hn : n < 2 ^ 64) : (SBool.cmp .eq .W64 (.var i) (.var j)).eval E = decide (n = cap.toNat) := by
  show (low .W64 (E.vars i) == low .W64 (E.vars j)) = _
  rw [low_W64, low_W64, hi, hj, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hn]

/-- **`streams`' `grow_one`**, from a full buffer to 695. -/
theorem grow_s (he : Entry c) (hl : EoLabs c) (hgs : GrowOneSpecForAlloc blockGrowOneSym 40 8 c.rt c.S)
    (hO : MidOk c bl0 M0 h ss.length ps.length tm) {A : Cut2} {mA : List (Nat × Nat)} (hrsA : A.rs = rs2 ++ mA)
    (hlb : A.labels = labels2) (hdA : A.dirty = lim0) (hbA : A.bounds = frameAl) {σ : List (Nat × Sym)}
    (hσ : (σ.all fun q ↦ decide (124 ≤ q.1 ∧ q.1 ≠ 156)) = true) {S : SState}
    (hok : callOk2 σ [] strRes A c695 12 S lim0 [(0, 88, 104)] [] = true) (hW8 : writesWithin S [(0, 0, 8)] = true)
    (hr : S.reg .rsp = some (.ptr 0 0) ∧ S.reg .rdi = some (.ptr 0 88))
    (hw0 : (⟨0, 88, 8, .var 56⟩ : Write) ∈ A.words) (hw8 : (⟨0, 96, 8, .var 57⟩ : Write) ∈ A.words)
    (hA : AtMid k c D A g0 g1 bl0 M0 e p s v h ss ps g st)
    (hwin : ∀ r b sz, 12 ≤ r → (A.envAt k g st.data).regions[r]? = some (b, sz) → ∀ i < sz,
      InArea c (b + BitVec.ofNat 64 i))
    (hm : Match (A.envAt k g st.data) S st'.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st' (.call blockGrowOneSym 695)) (hfull : ss.length = h.s.cap.toNat) :
    Eventually (step1 Host.exe) (fun st2 ↦ (∃ (h' : StrHdr) (g' : Nat → BitVec 64),
      MidOk c bl0 M0 h' ss.length ps.length tm ∧ ss.length < h'.s.cap.toNat ∧
      (∀ j, 124 ≤ j → g' j = gOf σ (A.envAt k g st.data) j) ∧ AtMid k c D c695 g0 g1 bl0 M0 e p s v h' ss ps g' st2) ∨
      AtAllocFailure st2) st' := by
  have hP := hA.at'.p
  have hrs : A.rs = baseRs ++ ([(52, 32), (156, 16)] ++ mA) := hrsA.trans (List.append_assoc _ _ _)
  have hs32 := hO.s32
  obtain ⟨σ', hrt⟩ := hP.rt
  have hall : ∀ q ∈ σ, 124 ≤ q.1 ∧ q.1 ≠ 156 := fun q hq ↦ of_decide_eq_true (List.all_eq_true.mp hσ q hq)
  have hW := callOk2_within hok
  have hkm : c.fr.Keeps st'.data := hA.at'.kept.trans (hm.kept_ro hA.at'.wf)
  have hr0 := region0 hrs hA.at'
  have hrsp1 : rspOf st'.data = c.fr.base := by
    rw [show rspOf st'.data = _ from hm.regs .rsp _ hr.1]
    show (A.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq hr0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  have hL := hP.leaf (g' := g) he hrs hA.at' (hO.heldM rfl rfl) hm hW fun _ _ ↦ rfl
  have hrt1 : c.fr.RtNow σ' (h.blocks ++ bl0) st'.data := rtNow_leaf hA.at' hrt hm hW (frame_writes he hrs hA.at' hrt)
  have hrt2 := rtNow_mem hrt1 fun b ↦ (perm_s (h := h) (bl0 := bl0)).symm.mem_iff
  have hnd2 := (perm_s (h := h) (bl0 := bl0)).nodup_iff.mp hO.nd
  have hdi : reg st'.data .rdi = c.fr.base + BitVec.ofNat 64 88 := (hm.regs .rdi _ hr.2).trans (eval_ptr hr0 88)
  have fword : ∀ {o j : Nat}, 8 ≤ o → o + 8 ≤ frameSize → (⟨0, o, 8, .var j⟩ : Write) ∈ A.words →
      WordAt st'.data.dmem (c.fr.base + BitVec.ofNat 64 o) 8 (g j).toNat := fun ho ho' hw ↦
    frame_known he hrs hA.at' hm hW8 (t := 8) (fun a h ↦ .inl (lim8 hrs hA.at' a h (by decide))) ho ho' hw
  have w0 := fword (by decide) (by decide) hw0
  have w8 := fword (by decide) (by decide) hw8
  rw [hA.mid.g56] at w0
  rw [hA.mid.g57] at w8
  have hpre := grow_pre (size := 40) (align := 8) (o := 88) he hrt2 hrsp1 hkm hL.df hdi (by decide) (by decide) w0 w8
    hO.sLt (by rw [← hfull, show minCap 40 = 4 from rfl]; omega)
  refine (hdr_call (o := 88) (n := 16) he hl (A := A) (B := c695) hrsA rfl hlb hdA rfl hbA rfl rfl
    (σ := σ) (resM := strRes) (List.all_eq_true.mpr fun q hq ↦ decide_eq_true (by have := hall q hq; omega)) (by decide)
    (by decide) hok
    (P' := fun g' d ↦ ∃ h' : StrHdr, MidOk c bl0 M0 h' ss.length ps.length tm ∧ ss.length < h'.s.cap.toNat ∧
      (∀ j, 124 ≤ j → g' j = gOf σ (A.envAt k g st.data) j) ∧ NewG g1 e p s v g' ∧ MidG h' ss.length ps.length g' ∧
      PAft c g0 (h'.blocks ++ bl0) (StrM c M0 h' ss ps) g' d)
    hA.at' (fun a h ↦ .inl h) hm hpc hrsp1 (old := h.s.block 40) (fun _ hb ↦ List.mem_append_left _ hb) hrt2
    (fun r b sz h12 hr' i hi ↦ ?_) (Stp := AtAllocFailure)
    (Qc := fun m m' ↦ ProverAsm.Statement.RawVec.GrowOnePostFor 40 8 c.rt c.S σ' h.s m m')
    (hgs σ' h.s) hpre fun d2 hq ↦ ?_).mono fun st2 h2 ↦ h2.imp_left fun ⟨g', hB⟩ ↦ by
      obtain ⟨h', a1, a2, a3, a4, a5, a6⟩ := hB.p
      exact ⟨h', g', a1, a2, a3, a4, a5, { hB with p := a6 }⟩
  · obtain ⟨-, a2, a3, -, -⟩ := (hwin r b sz h12 hr' i hi).off he.ok
    refine ⟨fun h ↦ a3 (hrt1.own _ h), fun h ↦ a2 (he.ok.scratch_sub hrsp1 (scratchRet_of_scratch' h)),
      fun ⟨X, hX, hin⟩ ↦ ?_⟩
    obtain ⟨j, hj, e'⟩ := SegRun.inRange_addr hin
    rw [e'] at a3
    exact a3 (hrt1.heapish (mem_s hX) j hj)
  · obtain ⟨hdf2, hpost, x', hG⟩ := grow_post (o := 88) he hrt2 hnd2 hrsp1 hkm hdi (by decide) hq
    obtain ⟨hO', hM', hrt'⟩ := grown_s hO hL.mem hG
    have hgk : ∀ j, j < 56 ∨ 57 < j → gC σ [] strRes (A.envAt k g st.data) d2 j = gOf σ (A.envAt k g st.data) j :=
      fun j hj ↦ gC_gok σ [] strRes (A.envAt k g st.data) d2 j (by
        simp only [exOf, strRes, List.map_nil, List.map_cons, List.nil_append, List.contains_eq_mem,
          decide_eq_false_iff_not, List.mem_cons, List.not_mem_nil, or_false]
        omega)
    have hgl : ∀ j < 124, j < 56 ∨ 57 < j → gC σ [] strRes (A.envAt k g st.data) d2 j = g j := fun j hj hj' ↦
      (hgk j hj').trans (gOf_below (n := 124) (fun q hq ↦ (hall q hq).1) hj)
    have hb0 : (A.envAt k g st.data).base 0 = c.fr.base := Env.base_eq hr0
    have hgw : ∀ {j o : Nat} {x : BitVec 64}, gC σ [] strRes (A.envAt k g st.data) d2 j =
        word d2.dmem ((A.envAt k g st.data).base 0 + BitVec.ofNat 64 o) →
        WordAt d2.dmem (c.fr.base + BitVec.ofNat 64 o) 8 x.toNat →
        gC σ [] strRes (A.envAt k g st.data) d2 j = x := fun e hw ↦ by
      rw [e, hb0, ProverAsm.Runtime.word_of_wordAt hw, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact ⟨hpost, { h with s := x' }, hO', hfull ▸ hG.more, fun j hj ↦ hgk j (by omega),
      hA.new.of fun i hi hi' ↦ hgl i hi (by omega),
      { g56 := hgw (o := 88) rfl hG.w0
        g57 := hgw (o := 96) rfl hG.w8
        g58 := (hgl 58 (by decide) (by decide)).trans hA.mid.g58
        g59 := (hgl 59 (by decide) (by decide)).trans hA.mid.g59
        g60 := (hgl 60 (by decide) (by decide)).trans hA.mid.g60
        g61 := (hgl 61 (by decide) (by decide)).trans hA.mid.g61
        g62 := (hgl 62 (by decide) (by decide)).trans hA.mid.g62
        g63 := (hgl 63 (by decide) (by decide)).trans hA.mid.g63
        g64 := (hgl 64 (by decide) (by decide)).trans hA.mid.g64
        g65 := (hgl 65 (by decide) (by decide)).trans hA.mid.g65 },
      { df := hdf2
        ghosts := fun j hj ↦ (hgl j (by omega) (by omega)).trans (hP.ghosts j hj)
        rt := hrt'
        mem := hM' }⟩

/-- **695's step**: the pointer's cache, into 697. -/
theorem c695_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hO : MidOk c bl0 M0 h ss.length ps.length tm)
    (hlt : ss.length < h.s.cap.toNat) (hen : EntOk c we s (g 139) (g 138).toNat)
    (hA : AtMid k c D c695 g0 g1 bl0 M0 e p s v h ss ps g st) :
    Eventually (step1 Host.exe) (At697 k c D g0 g1 bl0 M0 e p s v ss ps tm we) st :=
  At2.walk hp hA.at' wk695 ⟨trivial, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ .done _ (push_edge he hl hO hlt (A := c695) (mA := []) rfl rfl rfl rfl (by decide) rfl
      ok_c695 hA hm hpc hen), trivial⟩

/-- **The search's end**: the entries found, or none, and room for the stream, to 697. -/
theorem end_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c)
    (hgs : GrowOneSpecForAlloc blockGrowOneSym 40 8 c.rt c.S) (hS : StrA c bl0 M0 h ss ps tm) (hroom : 0 < h.t.growth)
    (hW : WitOk c M0 we) (hA : AtEnd k c D g0 g1 bl0 M0 e p s v h ss ps st) :
    Eventually (step1 Host.exe) (fun st' ↦ At697 k c D g0 g1 bl0 M0 e p s v ss ps tm we st' ∨ AtAllocFailure st')
      st := by
  have hO := hS.midOk hroom
  have hs32 := hO.s32
  have hle := hO.sLe
  have mid : ∀ {B : Cut2} {g : Nat → BitVec 64} {st : MachineState}, AtNew k c D B g0 g1 bl0 M0 e p s v h ss ps g st →
      AtMid k c D B g0 g1 bl0 M0 e p s v h ss ps g st := fun hN ↦
    ⟨hN.new, ⟨hN.str.g56, hN.str.g57, hN.str.g58, hN.str.g59, hN.str.g60, hS.ok.len ▸ hN.str.g61, hN.str.g62,
      hN.str.g63, hN.str.g64, hN.str.g65⟩, hN.at'⟩
  -- after `grow_one`
  have after : ∀ {σ : List (Nat × Sym)} {E : Env} {st1 : MachineState},
      EntOk c we s (gOf σ E 139) (gOf σ E 138).toNat →
      ((∃ (h' : StrHdr) (g' : Nat → BitVec 64), MidOk c bl0 M0 h' ss.length ps.length tm ∧ ss.length < h'.s.cap.toNat ∧
        (∀ j, 124 ≤ j → g' j = gOf σ E j) ∧ AtMid k c D c695 g0 g1 bl0 M0 e p s v h' ss ps g' st1) ∨
        AtAllocFailure st1) →
      Eventually (step1 Host.exe) (fun st' ↦ At697 k c D g0 g1 bl0 M0 e p s v ss ps tm we st' ∨ AtAllocFailure st')
        st1 := fun hen h1 ↦ h1.elim (fun ⟨h', g', a1, a2, a3, a4⟩ ↦
          (c695_step hp he hl a1 a2 (by rw [a3 139 (by decide), a3 138 (by decide)]; exact hen) a4).mono fun _ ↦ .inl)
        fun h1 ↦ .done _ (.inr h1)
  rcases hA with ⟨hs, g, hN⟩ | ⟨i, his, hb, g, h135, h137, hN⟩
  · -- no entry
    have hN' := mid hN
    obtain ⟨k0, k1⟩ := ok_c687
    have hf := full_eval (E := c687.envAt k g st.data) hN'.mid.g58 hN'.mid.g56 (by omega)
    refine At2.walk hp hN.at' wk687 ⟨trivial, rfl, trivial⟩
      ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
    · have hc1 : (!decide (ss.length = h.s.cap.toNat)) = true := (congrArg (!·) hf).symm.trans hc.1
      have hne : ss.length ≠ h.s.cap.toNat := by simpa using hc1
      exact .done _ (.inl (push_edge he hl hO (by omega) (A := c687) (mA := []) rfl rfl rfl rfl (by decide) rfl k0 hN'
        hm hpc (.inl ⟨hs, rfl⟩)))
    · have hc1 : (!decide (ss.length = h.s.cap.toNat)) = false := (congrArg (!·) hf).symm.trans hc.1
      have hfull : ss.length = h.s.cap.toNat := by simpa using hc1
      refine (grow_s he hl hgs hO (A := c687) (mA := []) rfl rfl rfl rfl (by decide) k1 grow_writes.2.2.1 call_c687_1
        (by decide +kernel) (by decide +kernel) hN' (fun r b sz h12 hr ↦ ?_) hm hpc hfull).bind fun st2 ↦
          after (.inl ⟨hs, rfl⟩)
      have hr' : (c687.regions g)[r]? = some (b, sz) := hr
      rw [Cut.regions_get, List.getElem?_eq_none (show c687.rs.length ≤ r from h12)] at hr'
      cases hr'
  · -- the first entry of the name
    have hN' := mid hN
    obtain ⟨-, -, k2, k3⟩ := ok_c632
    obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.mp his
    have hr12 : (c632.envAt k g st.data).regions[12]? = some (g 135, 48) := rfl
    have b12 : (c632.envAt k g st.data).base 12 = c.entryAt i := (Env.base_eq hr12).trans h135
    obtain ⟨w32, w40⟩ := hW.ents _ hN.at'.p.mem.1 i hi
    have l32 : (c632.envAt k g st.data).load 12 32 8 = (we i).1 := by
      rw [load12 b12 rfl w32, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have l40 : ((c632.envAt k g st.data).load 12 40 8).toNat = (we i).2 := by
      have hlt := ProverAsm.Runtime.wordOf_lt_pow st.data.dmem (c.entryAt i + BitVec.ofNat 64 40) 8
      rw [w40.2] at hlt
      rw [load12 b12 rfl w40, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by simpa using hlt)]
    have hen : EntOk c we s ((c632.envAt k g st.data).load 12 32 8) ((c632.envAt k g st.data).load 12 40 8).toNat :=
      .inr ⟨i, his, hb, l32, l40⟩
    have hf := full_eval (E := c632.envAt k g st.data) hN'.mid.g58 hN'.mid.g56 (by omega)
    have hz : (SBool.not (zeroS (.var 137))).eval (c632.envAt k g st.data) = false := by
      show (!(zeroS (.var 137)).eval (c632.envAt k g st.data)) = false
      rw [zero32, Bool.not_eq_false']
      exact decide_eq_true h137
    refine At2.walk hp hN.at' wk632 ⟨trivial, trivial, rfl, trivial, trivial⟩
      ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_,
        trivial⟩
    · exact absurd (hz.symm.trans hc.2.1) (by decide)
    · exact absurd (hz.symm.trans hc.2.1) (by decide)
    · have hfull : ss.length = h.s.cap.toNat := of_decide_eq_true (hf.symm.trans hc.1)
      refine (grow_s he hl hgs hO (A := c632) (mA := [(135, 48)]) rfl rfl rfl rfl (by decide) k2 grow_writes.2.1
        call_c632_2 (by decide +kernel) (by decide +kernel) hN' (fun r b sz h12 hr j hj ↦ ?_) hm hpc hfull).bind
          fun st2 ↦ after hen
      have hlt : r < 13 := by
        by_contra hc'
        have hr' : (c632.regions g)[r]? = some (b, sz) := hr
        rw [Cut.regions_get, List.getElem?_eq_none (show c632.rs.length ≤ r by show 13 ≤ r; omega)] at hr'
        cases hr'
      obtain rfl : r = 12 := by omega
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hr12.symm.trans hr))
      rw [h135]
      exact ⟨_, _, (he.wit i hi).1, ProverX64V3Clmul.Hints.inRange_off0 hj⟩
    · have hne : ss.length ≠ h.s.cap.toNat := of_decide_eq_false (hf.symm.trans hc.1)
      exact .done _ (.inl (push_edge he hl hO (by omega) (A := c632) (mA := [(135, 48)]) rfl rfl rfl rfl (by decide) rfl
        k3 hN' hm hpc hen))

#guard_axioms end_step

end

end

end ProverX64V3Clmul.Execute.ExecOnce
