module

public import ProverX64V3Clmul.Shim.Start.FGDrops
public import ProverX64V3Clmul.Shim.Start.HintFrames
public import ProverX64V3Clmul.Shim.Drop.Hints.Elem
public import ProverX64V3Clmul.Shim.Start.KitB

/-!
# `start`'s phase F: `decode_hint`'s failure (`dh` to `dhErr` to `errMap`)

- `w32_ones`: a leaf's test of a status word's low half against all ones;
- `dh_dhErr`: `decode_hint` failed with `s`, the status in R15;
- `listFree`, `listBlocks_congr`, `RHintAt.tag_lt`: a `Vec<RHint>`'s blocks as its drop frees them;
- `dhErr_errMap`: the list's drop (`drop_glue::<Vec<RHint>>`), then `errMap`.
-/

namespace ProverX64V3Clmul.Shim.Start

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement
open ProverAsm.Model.End ProverAsm.Model.Shim ProverAsm.Model.Execute
open ProverX64V3Clmul.Shim (RtNow TodoOk)
open ProverX64V3Clmul.DropGlue (vecFree ptrOf arrayFree)
open ProverAsm.Model.End.Repr (RHintAt VecBody elemAddr)
open ProverX64V3Clmul.Prove.LeanvmProverPinStart (code)

@[expose] public section

/-- A leaf's test of a ghost's low half against all ones. -/
theorem w32_ones [Kraken.Labels] {env : Env} {j : Nat} {b : Bool}
    (h : (SBool.cmp .eq .W32 (.var j) (.lit 18446744073709551615)).eval env = b) :
    (env.vars j).toNat % 2 ^ 32 = 2 ^ 32 - 1 ↔ b = true := by
  rw [← h]
  simp only [SBool.eval, CmpOp.apply, Sym.eval, beq_iff_eq]
  rw [← BitVec.toNat_inj, toNat_low, toNat_low, BitVec.toNat_ofNat]
  have e : (18446744073709551615 : Nat) % 2 ^ 64 % 2 ^ Width.W32.bits = 2 ^ 32 - 1 := by decide
  rw [e]

/-- An `RHint`'s tag is below `16`. -/
theorem RHintAt.tag_lt {d : DataMem} {a : BitVec 64} {x : RHint} (h : RHintAt d a x) :
    DecodeOp.u32At d a 0 < 16 := by
  cases x <;> simp only [RHintAt] at h <;> rw [h.1] <;> decide

/-- **What an `RHint`'s drop frees** is its blocks' addresses. -/
theorem rhintFree_eq (d : DataMem) (e : BitVec 64) :
    (ProverAsm.Model.End.rhintBlocks d e).map (·.1) = rhintFree d e := by
  have h16 : ∀ k, fieldOf d (e + 16#64) k = fieldOf d e (k + 2) := fun k ↦ by
    rw [show (16#64 : BitVec 64) = 8#64 + 8#64 from rfl, ← BitVec.add_assoc, fieldOf_succ,
      fieldOf_succ]
  have h8 : ∀ k, fieldOf d (e + 8#64) k = fieldOf d e (k + 1) := fieldOf_succ d e
  have hv : ∀ (size : Nat) (o : BitVec 64) (k : Nat), (∀ j, fieldOf d o j = fieldOf d e (j + k)) →
      (vecBlock size (fieldOf d e k) (fieldOf d e (k + 1))).map (·.1) = vecFree d o := by
    intro size o k ho
    unfold vecBlock vecFree ptrOf
    rw [ho 0, ho 1, Nat.zero_add, Nat.add_comm 1 k]
    split <;> rfl
  rw [Drop.Hints.rhintBlocks_eq, ← u32_zero]
  unfold rhintFree
  generalize DecodeOp.u32At d e 0 = w
  rcases (show w = 4 ∨ w = 6 ∨ w = 7 ∨ w = 15 ∨ (w ≠ 4 ∧ w ≠ 6 ∧ w ≠ 7 ∧ w ≠ 15) by omega) with
    rfl | rfl | rfl | rfl | ⟨h4, h6, h7, h15⟩
  · show (vecBlock 4 (fieldOf d e 2) (fieldOf d e 3)).map (·.1) = vecFree d (e + 16#64)
    exact hv 4 _ 2 h16
  · show (vecBlock 1 (fieldOf d e 2) (fieldOf d e 3)).map (·.1) = vecFree d (e + 16#64)
    exact hv 1 _ 2 h16
  · show (vecBlock 1 (fieldOf d e 2) (fieldOf d e 3)).map (·.1) = vecFree d (e + 16#64)
    exact hv 1 _ 2 h16
  · show (vecBlock 1 (fieldOf d e 1) (fieldOf d e 2)).map (·.1) = vecFree d (e + 8#64)
    exact hv 1 _ 1 h8
  · simp only [h15, h4, show ¬ (w = 6 ∨ w = 7) by omega, ↓reduceIte, List.map_nil]

/-- **What a `Vec<RHint>`'s drop frees**: its blocks' addresses (`listBlocks`), at the header's
words. -/
theorem listFree {d : DataMem} {a : BitVec 64} {cap p len : Nat} (h0 : fieldOf d a 0 = cap)
    (h1 : fieldOf d a 1 = p) (h2 : fieldOf d a 2 = len) :
    (listBlocks d cap p len).map (·.1) = rhintVecFree d a := by
  unfold listBlocks rhintVecFree ProverAsm.Model.End.arrayBlocks arrayFree vecFree vecBlock ptrOf
  rw [List.map_append, List.map_flatMap, h0, h1, h2]
  congr 1
  · exact List.flatMap_congr fun j _ ↦ rhintFree_eq d _
  · split <;> rfl

/-- **A list's blocks in memory agreeing on its buffer**: the same. -/
theorem listBlocks_congr {d d' : DataMem} {cap p len : Nat} (hle : len ≤ cap)
    (hag : AgreeAt d d' (BitVec.ofNat 64 p) (40 * cap)) :
    listBlocks d' cap p len = listBlocks d cap p len := by
  unfold listBlocks ProverAsm.Model.End.arrayBlocks
  congr 1
  refine List.flatMap_congr fun j hj ↦ ?_
  have hj' := List.mem_range.mp hj
  have he : AgreeAt d d' (BitVec.ofNat 64 p + BitVec.ofNat 64 (40 * j)) 40 := hag.elem (by omega)
  rw [Drop.Hints.rhintBlocks_eq, Drop.Hints.rhintBlocks_eq]
  have e4 : ProverAsm.Runtime.wordOf d' (BitVec.ofNat 64 p + BitVec.ofNat 64 (40 * j)) 4 =
      ProverAsm.Runtime.wordOf d (BitVec.ofNat 64 p + BitVec.ofNat 64 (40 * j)) 4 := by
    have := he.wordOf (o := 0) (w := 4) (by decide)
    simpa using this
  have ef : ∀ k < 4, fieldOf d' (BitVec.ofNat 64 p + BitVec.ofNat 64 (40 * j)) k =
      fieldOf d (BitVec.ofNat 64 p + BitVec.ofNat 64 (40 * j)) k :=
    fun k hk ↦ he.field (by omega)
  rw [e4, ef 1 (by decide), ef 2 (by decide), ef 3 (by decide)]

section
variable [Host] {c : SC}

/-- **`decode_hint` failed** with `s`: its status's high half to R15, `dhErr`. -/
theorem dh_dhErr (h : SHyp c) {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtS c dh (PDh c) g s) {s1 : MachineState}
    (hm : Match (dh.envAt c.k g s.data) wDh.S0 s1.data)
    (hc : (SBool.cmp .eq .W32 (.var 78) (.lit 18446744073709551615)).eval
      (dh.envAt c.k g s.data) = true)
    (hpc : s1.pc = Host.addrOf (c.k + dhErr.i)) :
    AtS c dhErr (PDhErr c) (gOf σDh0_dhErr (dh.envAt c.k g s.data)) s1 := by
  obtain ⟨o, names, prog, m, lists, arms, rest, acc, orc, r, hR, hne, h60, h62, h77, hlt, h72, h73,
    hlead, hcons, h74, h76, h75, h75a, hcap, hbody, hres⟩ := hA.p
  have henv : (dh.envAt c.k g s.data).vars = g := rfl
  have h78 : (g 78).toNat % 2 ^ 32 = 2 ^ 32 - 1 := (w32_ones hc).mpr rfl
  obtain ⟨sv, rfl, -, hs, hb, hmap⟩ : ∃ sv, r = .error sv ∧ (g 78).toNat % 2 ^ 32 = 2 ^ 32 - 1 ∧
      (g 78).toNat / 2 ^ 32 = sv ∧
      SBase c (nameOpBlocks (lo g) ++ ProverAsm.Model.End.hintsBlocks s.data.dmem c.mapA ++
        listBlocks s.data.dmem (g 74).toNat (g 75).toNat acc.length) s.data ∧
      MapHolds c s.data.dmem c.mapA m := by
    rcases hres with hr | ⟨-, -, -, hlt16, -⟩
    · exact hr
    · omega
  -- The run's next record, the one `decode_hint` failed on.
  have hrl := runLen_le rest
  obtain ⟨rec, these, hL⟩ : ∃ rec these,
      (rest.take (runLen rest)).drop acc.length = rec :: these :=
    List.exists_cons_of_ne_nil fun he ↦ by
      have := congrArg List.length he
      simp only [List.length_drop, List.length_take, List.length_nil] at this
      omega
  rw [hL] at hlead hcons
  have hfail : Leads (start c.hd c.ct) (o ++ orc) (fail sv) :=
    hlead.trans fun r' ↦ Leads.bind_error (f := restF c.hd c.ct names prog)
      (listAt_hint_fail (m := m) (pc := pcOf (rest.getD 0 [])) (acc := acc) (these := these)
        (tail := rest.drop (runLen rest)) hcons) r'
  obtain ⟨hok, hlim, hcv⟩ := ckDh0_dhErr
  refine edge_step h rfl hA hb hm hpc (B := dhErr) (P' := PDhErr c) (σs := σDh0_dhErr)
    (p := 6) hok hlim hcv (fresh2_none (by decide)) (fun _ hq ↦ (List.not_mem_nil hq).elim)
    (fun _ hq ↦ (List.not_mem_nil hq).elim) fun hb1 hsame ↦ ?_
  have hdm := dmem_nil hsame
  have hg : ∀ j, j ≠ 29 → gOf σDh0_dhErr (dh.envAt c.k g s.data) j = g j := fun j hj ↦ by
    rw [gOf_none (by simp [σDh0_dhErr, hj]), henv]
  have hsv : (g 78).toNat / 2 ^ 32 < 2 ^ 32 := by
    have h64 := (g 78).isLt
    exact Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact h64)
  refine ⟨o ++ orc, sv, acc, hfail, ?_, by rw [← hs]; exact hsv, ?_, ?_, ?_, ?_, ?_⟩
  · rw [gOf_some rfl, ev_shrw32, BitVec.toNat_ofNat]
    show (g 78).toNat / 2 ^ 32 % 2 ^ 64 = sv
    rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (g 78).isLt)]
    exact hs
  · rw [nameOpBlocks_gOf henv rfl rfl rfl rfl, hg 74 (by decide), hg 75 (by decide), hdm]
    exact hb1
  · rw [hdm]
    obtain ⟨-, -, -, -, -, hok', -⟩ := hmap
    exact hok'
  · rw [hg 76 (by decide)]; exact h76
  · rw [hg 75 (by decide)]; exact h75
  · rw [hg 74 (by decide), hg 75 (by decide), hdm]; exact hbody

/-- The `Vec<RHint>` header's words at `336(%rsp)`, as `dhErr`'s ghosts `74` to `76` (`listW`), in
memory that keeps the frame from byte `8`. -/
theorem dhErr_fields {g : Nat → BitVec 64} {s : MachineState}
    (hA : AtS c dhErr (PDhErr c) g s) {d : DataMem}
    (hag : ∀ i, 8 ≤ i → i < fsz + 8 →
      d.get? (c.base + BitVec.ofNat 64 i) = s.data.dmem.get? (c.base + BitVec.ofNat 64 i)) :
    fieldOf d (c.base + BitVec.ofNat 64 336) 0 = (g 74).toNat ∧
      fieldOf d (c.base + BitVec.ofNat 64 336) 1 = (g 75).toNat ∧
      fieldOf d (c.base + BitVec.ofNat 64 336) 2 = (g 76).toNat := by
  have hfsz : fsz = 976 := rfl
  have hk : ∀ k < 3, fieldOf d (c.base + BitVec.ofNat 64 336) k =
      ProverAsm.Runtime.wordOf s.data.dmem (c.base + BitVec.ofNat 64 (336 + 8 * k)) 8 := fun k hk ↦ by
    unfold fieldOf
    rw [ProverAsm.Model.End.Repr.addr_add]
    exact ProverAsm.Runtime.wordOf_congr fun i hi ↦ by
      rw [ProverAsm.Model.End.Repr.addr_add]
      exact hag _ (by omega) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [hk 0 (by decide)]; exact frame_word (A := dhErr) rfl hA (X := 328) (j := 74) (by decide)
  · rw [hk 1 (by decide)]; exact frame_word (A := dhErr) rfl hA (X := 336) (j := 75) (by decide)
  · rw [hk 2 (by decide)]; exact frame_word (A := dhErr) rfl hA (X := 344) (j := 76) (by decide)

/-- **`decode_hint`'s failure**: the list dropped (`drop_glue::<Vec<RHint>>`), then `errMap`. -/
theorem dhErr_step (h : SHyp c) (hp : Placed code c.k) (hdrop : RHintVecDropSpec c.rt c.S)
    {Q : MachineState → Prop}
    (kMap : ∀ g s, AtS c errMap (PErrMap c) g s → Eventually (step1 Host.exe) Q s) :
    ∀ g s, AtS c dhErr (PDhErr c) g s → Eventually (step1 Host.exe) Q s := by
  intro g s hA
  obtain ⟨o, sv, acc, hlead, h29, hlt, hb, htab, h76, h75, hbody⟩ := hA.p
  have hrs : dhErr.rs.take 6 = baseRs := rfl
  have henv : (dhErr.envAt c.k g s.data).vars = g := rfl
  have := h.rsp
  have hbt := SC.base_toNat h
  have hfsz : fsz = 976 := rfl
  refine At2.walk hp hA wDhErr ⟨rfl, trivial⟩ ⟨fun s1 ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨hok, hlim, hcv, hrsp0, hrdi0⟩ := ckDhErr0_errMap
  have hw := callOk2_ww hok
  -- The list's blocks, its buffer last.
  have hlen : acc.length ≤ (g 74).toNat := hbody.1
  generalize hL : listBlocks s.data.dmem (g 74).toNat (g 75).toNat acc.length = L at hb
  have hnd : (nameOpBlocks g ++ ProverAsm.Model.End.hintsBlocks s.data.dmem c.mapA ++ L).Nodup :=
    let ⟨_, _, ht, _⟩ := hb.2.1; ht.1
  refine (give_call h hrs rfl rfl hA hb hm hpc (B := errMap) rfl hw hlim hrsp0
    (sg := σDhErr0_errMap) hok hcv (by decide) (fun _ _ hq ↦ (List.not_mem_nil hq).elim)
    (fun _ _ hq ↦ (List.not_mem_nil hq).elim) (G := L)
    (todo' := nameOpBlocks g ++ ProverAsm.Model.End.hintsBlocks s.data.dmem c.mapA)
    (fun b hb ↦ List.mem_append_right _ hb) (hnd.sublist (List.sublist_append_left _ _))
    (fun b hb ↦ ⟨List.mem_append_left _ hb, fun hb' ↦ List.disjoint_of_nodup_append hnd hb hb'⟩)
    (fun σ ↦ hdrop σ L)
    (fun σ hn ht hpre hdf hk hrsp hsame ↦ ?_) fun s2 hb2 hkeep hheld ↦ ?_).bind
    fun s2 h2 ↦ kMap _ s2 h2
  · have hrdi : reg s1.data .rdi = c.base + BitVec.ofNat 64 336 := leaf_ptr0 rfl hA.fixed hm hrdi0
    have hag1 := statics_leaf h hrs hA.fixed hlim hb.2.2.2.2 hsame
    obtain ⟨hjt, hap, hobjs, hgot⟩ := jtObjs h hn hk hrsp hag1 (o := 336) (n := 24) (by decide)
      (by decide) (by decide)
    obtain ⟨f0, f1, f2⟩ := dhErr_fields hA (d := s1.data.dmem) fun i h8 hi ↦
      hsame _ (frame_not_ret h hrs hA.fixed h8 hi)
    -- The list's blocks are fresh, kept by the leaf.
    have hfr : ∀ b ∈ L, ∀ i < b.2, c.rc.Fresh (b.1 + BitVec.ofNat 64 i) := fun b hb' i hi ↦
      (ht.2 b (List.mem_append_right _ hb')).2.1 i hi
    have hagL : ∀ b ∈ L, AgreeAt s.data.dmem s1.data.dmem b.1 b.2 := fun b hb' i hi ↦
      hsame _ (fresh_not_lim h hrs hA.fixed hlim (hfr b hb' i hi))
    have hbuf : (g 74).toNat ≠ 0 →
        (BitVec.ofNat 64 (g 75).toNat, 40 * (g 74).toNat) ∈ L := fun h0 ↦ by
      rw [← hL]
      unfold listBlocks vecBlock
      simp only [h0, ↓reduceIte]
      exact List.mem_append_right _ (List.mem_singleton_self _)
    have hL1 : listBlocks s1.data.dmem (g 74).toNat (g 75).toNat acc.length = L := by
      rw [← hL]
      refine listBlocks_congr hlen fun i hi ↦ ?_
      exact hagL _ (hbuf (by omega)) i hi
    have hfree : L.map (·.1) = rhintVecFree s1.data.dmem (reg s1.data .rdi) := by
      rw [hrdi, ← hL1, ← h76, listFree f0 f1 f2]
    refine ⟨⟨⟨by unfold DropGlue.VecOk; rw [hrdi, f0, f2, h76]; exact hlen, fun j hj ↦ ?_⟩, hjt,
      by rw [hrdi]; exact hap, hpre, hdf, by rw [hrdi]; exact hobjs, by rw [hrdi]; exact hgot,
      hfree, hnd.sublist (List.sublist_append_right _ _),
      fun b hb' ↦ ⟨(ht.2 b (List.mem_append_right _ hb')).1,
        (ht.2 b (List.mem_append_right _ hb')).2.2.2⟩,
      fun b hb' i hi ↦ ⟨fun q hq hin ↦ ?_, fun hs ↦ scratchRet_not_fresh h hrsp hs (hfr b hb' i hi)⟩,
      fun r hr ↦ ?_⟩, fun m' ⟨⟨σ', hrp, hlive, hdf'⟩, hH⟩ ↦ ⟨hdf', hH, σ', hrp,
        fun b hb' ↦ mem_of_mem_eraseAll (by rw [hlive] at hb'; exact hb'),
        fun b hb' hn' ↦ by rw [hlive]; exact KeccakGkr.mem_eraseAll hb' hn'⟩⟩
    · -- The hints' tags.
      rw [hrdi, f2, h76] at hj
      have hj' : j < (g 74).toNat := by omega
      have he := (hbody.2.2.2.2 j hj).2
      have hag : AgreeAt s.data.dmem s1.data.dmem (elemAddr (g 75).toNat 40 j) 40 :=
        AgreeAt.elem (fun i hi ↦ hagL _ (hbuf (by omega)) i hi) hj'
      rw [hrdi]
      unfold ptrOf
      rw [f1]
      show DecodeOp.u32At s1.data.dmem (elemAddr (g 75).toNat 40 j) 0 < 16
      rw [hag.u32 (by decide)]
      exact RHintAt.tag_lt he
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
      have hf := hfr b hb' i hi
      rcases hq with rfl | rfl
      · dsimp only at hin
        rw [hrdi] at hin
        obtain ⟨j, hj, he⟩ := ProverX64V3Clmul.Shim.inRange_exists (show NoWrap (c.base + BitVec.ofNat 64 336) 24 by
          unfold NoWrap; rw [toNat_add_ofNat _ _ (by omega)]; omega) hin
        rw [ProverAsm.Model.End.Repr.addr_add] at he
        exact (held_frame h (show 336 + j < fsz + 8 by omega)).not_fresh (he ▸ hf)
      · have hjf := static_facts h rhintJt_static
        obtain ⟨j, hj, he⟩ := ProverX64V3Clmul.Shim.inRange_exists hjf.1 hin
        exact (static_byte h (List.mem_append_left _ rhintJt_static) hj).2.1 (he ▸ hf)
    · -- The hints the drop reads: the buffer's first `len`.
      rw [hrdi] at hr
      unfold rhintVecReads at hr
      rw [f2, h76] at hr
      split at hr
      · exact (List.not_mem_nil hr).elim
      · next hne =>
        rw [List.mem_singleton] at hr
        subst hr
        refine ⟨_, hbuf (by omega), ?_⟩
        have hp : ptrOf s1.data.dmem (c.base + BitVec.ofNat 64 336) 1 = BitVec.ofNat 64 (g 75).toNat := by
          unfold ptrOf; rw [f1]
        unfold ProverX64V3Clmul.Shim.Drop.Within
        dsimp only
        rw [hp]
        exact ⟨Nat.le_refl _, Nat.add_le_add_left (Nat.mul_le_mul_left 40 hlen) _⟩
  · -- `errMap`'s facts.
    have hnb : nameOpBlocks (gOf σDhErr0_errMap (dhErr.envAt c.k g s.data)) = nameOpBlocks g :=
      (nameOpBlocks_gOf henv rfl rfl rfl rfl).trans (nameOpBlocks_eq (lo_lt (by decide))
        (lo_lt (by decide)) (lo_lt (by decide)) (lo_lt (by decide)))
    have hfm : ∀ k < 4, fieldOf s2.data.dmem c.mapA k = fieldOf s.data.dmem c.mapA k := fun k hk ↦
      ProverAsm.Runtime.wordOf_congr fun i hi ↦ by
        show s2.data.dmem.get? (c.base + BitVec.ofNat 64 616 + BitVec.ofNat 64 (8 * k) +
          BitVec.ofNat 64 i) = s.data.dmem.get? (c.base + BitVec.ofNat 64 616 + BitVec.ofNat 64 (8 * k) +
          BitVec.ofNat 64 i)
        rw [ProverAsm.Model.End.Repr.addr_add, ProverAsm.Model.End.Repr.addr_add]
        exact hheld _ (held_frame h (by omega)) (frame_not_ret h hrs hA.fixed (by omega) (by omega))
    have hagH : ProverAsm.Model.End.Agree s.data.dmem s2.data.dmem
        (ProverAsm.Model.End.hintsBlocks s.data.dmem c.mapA) := fun b hb' i hi ↦
      hkeep b (List.mem_append_left _ (List.mem_append_right _ hb'))
        (fun hbL ↦ List.disjoint_of_nodup_append hnd (List.mem_append_right _ hb') hbL) i hi
    obtain ⟨hHB, hok2⟩ := ProverAsm.Model.End.hints_congr hagH (fun _ hx ↦ hx) hfm htab
    refine ⟨o, sv, hlead, by rw [gOf_some rfl]; exact h29, hlt, ?_, hok2⟩
    rw [hnb, hHB]
    exact hb2

end

end

end ProverX64V3Clmul.Shim.Start
