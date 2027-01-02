module

public import ProverAsm.Commit.X64.Rows.RbWhole
public import ProverAsm.Commit.X64.Rows.DeepEnd
import ProverAsm.Bus.X64.LayoutOf.Body.Entry
import ProverAsm.Heavy

/-!
# `additive_ntt_f64::rows` of a codeword that is not kept

- `BtSite.fin`: from the end of the last dispatch (2161) to the return, where `RowsPostOff` holds;
- `rows_rebuilt`: the whole arm of tag 2, from the entry to the return, to a failed allocation or to the C library's `abort`.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term
open ProverX64V3Clmul.Runtime (AllocAbort MemoryAbort ReserveStopFor)
open ProverAsm.Commit.X64.RebuildNext (NextSpec)
open ProverX64V3Clmul.Ntt.AdditiveNttF64Rows (code)
open ProverX64V3Clmul.Ntt.Transpose (pcsReserveSym)
open ProverX64V3Clmul.Ntt.RowsDisp (runSite br2Site Br2At)

set_option Elab.async false

@[expose] public section

/-- The ghosts after the last dispatch: ghost 57 is the address of `free`'s GOT slot. -/
def gE [Kraken.Labels] (g : Nat → BitVec 64) (j : Nat) : BitVec 64 := if j = 57 then gotAddr "free" else g j

/-- The frame's offsets that the last dispatch keeps. -/
def offBr2 (i : Nat) : Bool := (br2Site.wr ++ br2Site.pre).all fun w => decide (i < w.1) || decide (w.1 + w.2 ≤ i)

end

public section

section
variable [Host] {k : Nat} {rt : Runtime} {S Sr Sn N start deep maxG nl n : Nat} {σ0 σf σ : RtState} {T : Nat}
  {pool wp cell : BitVec 64} {sc : Scratches} {lane : Nat → Array K} {msg : List K} {ps : List Nat} {m0 : MachineData}
  {d1 : DataMem} {X : Tag2.Old} {val : Nat → Nat → K} {cap : Nat} {parts : List (Nat × Nat)}
  {ls : Nat → BitVec 64 × Nat} {bs : List (BitVec 64 × Nat)} {W : BitVec 64 → Prop} {g : Nat → BitVec 64}
  {st1 st : MachineState} {ev tb : BitVec 64}

omit [Host] in
theorem offBr2_off {i : Nat} (h : offBr2 i = true) : br2Site.Off i := by
  have h := List.all_eq_true.mp h
  exact ⟨fun w hw => by simpa using h w (List.mem_append_left _ hw), fun w hw => by simpa using h w (List.mem_append_right _ hw)⟩

namespace BtSite
variable (h : BtSite k rt S σ0 σf T pool wp cell sc N start deep maxG nl n lane msg ps m0 d1 X val cap parts ls bs W g
  st1 σ)
include h

/-- **At 2161**, from a walk that starts there. -/
theorem at2161 (R : Br2At (h.site.call parts.length) (h.job ev tb) k 2161 0 st1.data st) {σ2 : RtState}
    {ls2 : Nat → BitVec 64 × Nat} {bs2 : List (BitVec 64 × Nat)} {W2 : BitVec 64 → Prop}
    (h2 : AtSite rt S σ0 T pool wp cell sc N start n lane msg ps m0 (btL cap n ps X g) σ2 ls2 bs2 W2 st.data.dmem)
    {bl : List (BitVec 64 × Nat)}
    (hF : FreePre rt S (own2 σ2 bl) σ2 { m0 with dmem := st.data.dmem } ps msg.length bl) :
    At2 k { m0 with dmem := st.data.dmem } 608 (Out 608 [] (own2 σ2 bl) S { m0 with dmem := st.data.dmem })
      (Hp (own2 σ2 bl) { m0 with dmem := st.data.dmem }) Tag2.t0
      (Tag2.TlS rt (own2 σ2 bl) { m0 with dmem := st.data.dmem } (gE g) σ2.live) (gE g) st
      (rtRel (own2 σ2 bl).own) := by
  have hc : Std1 Tag2.dq = true := by decide +kernel
  have hC := h.arm.ctx h.site.stack
  have hres := (h.arm0.apart (reg m0 .rdi, 24) List.mem_cons_self).2.2
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 608 := base17 (m0 := { m0 with dmem := d1 }) h.cut
  have h5 : g 5 = reg m0 .rdi := h.cut.fixed.regs .rdi
  have hrg : ∀ i < 7, (Tag2.dq.regions g)[i]? = [(rspOf m0 - BitVec.ofNat 64 608, 616), (reg m0 .rdi, 24),
      (reg m0 .rsi, 48), (reg m0 .rdx, 72), (gotAddr "malloc", 8), (gotAddr "memcpy", 8), (off (rspOf m0) 8, 8)][i]? :=
    fun i hi => region1_eq (m0 := { m0 with dmem := d1 }) h.cut hc hi
  have hg : ∀ j ≤ 20, gE g j = g j := fun j hj => by
    unfold gE
    rw [ite_eq_right (by omega)]
  have hb : ∀ r < 7, (Tag2.t0.envAt k (gE g) st.data).base r = (Tag2.dq.envAt k g st1.data).base r := fun r hr =>
    base7 rfl rfl hg hr
  have hoff : ∀ i, 8 ≤ i → i < 616 → offBr2 i = true → st.data.dmem.get? (rspOf m0 - BitVec.ofNat 64 608 +
      BitVec.ofNat 64 i) = st1.data.dmem.get? (rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 i) := fun i h1 h2 h3 =>
    R.ended.frame i h1 h2 (offBr2_off h3)
  have b0 : (Tag2.dq.envAt k g st1.data).base 0 = rspOf m0 - BitVec.ofNat 64 608 := Env.base_eq (n := 616) (by
    show (Tag2.dq.regions g)[0]? = _
    rw [hrg 0 (by decide)]; rfl)
  have b4 : (Tag2.dq.envAt k g st1.data).base 4 = gotAddr "malloc" := Env.base_eq (n := 8) (by
    show (Tag2.dq.regions g)[4]? = _
    rw [hrg 4 (by decide)]; rfl)
  have b5 : (Tag2.dq.envAt k g st1.data).base 5 = gotAddr "memcpy" := Env.base_eq (n := 8) (by
    show (Tag2.dq.regions g)[5]? = _
    rw [hrg 5 (by decide)]; rfl)
  have h20 : g 20 = off (rspOf m0) 8 := congrArg Prod.fst (Option.some.inj
    (show some (g 20, 8) = some (off (rspOf m0) 8, 8) from hrg 6 (by decide)))
  have b7 : (Tag2.t0.envAt k (gE g) st.data).base 7 = gotAddr "free" := Env.base_eq (n := 8) rfl
  refine again (m0 := { m0 with dmem := d1 }) (d := st.data.dmem) h.cut rfl rfl R.pc rfl rfl (by decide) hg
    (fun i hi => ?_) (held7 hF.ctx hF.ground hrg)
    (slot7 hF.ctx hF.ground hres rfl rfl ((hg 17 (by decide)).trans h17) ((hg 5 (by decide)).trans h5) rfl)
    (Cut2.match_of (fun p hp => ?_) (words_again [57] [⟨7, 0, 8, .label "free"⟩]
      h.cut.m rfl rfl rfl hg (fun j hj => ?_) (by decide +kernel) (fun w hw hw' i hi => ?_)
      fun w hw i hi => ?_) (fun p hp => ?_) (fun p hp => ?_) (fun p hp => by cases hp) (fun p hp => by cases hp))
    ⟨R.df, fun _ _ => rfl, σ2, ⟨h2.since.disp.1, fun a ha => .inl (.inl ha), fun _ _ hn => hn, rfl, rfl⟩, rfl⟩
  · have := hoff (608 + i) (by omega) (by omega) (by
      have : ∀ i < 8, offBr2 (608 + i) = true := by decide
      exact this i hi)
    have e : rspOf m0 - BitVec.ofNat 64 608 + BitVec.ofNat 64 (608 + i) = off (rspOf m0) i := by
      rw [← addr_add, BitVec.sub_add_cancel]
    rw [e] at this
    rw [show off (rspOf { m0 with dmem := d1 }) i = off (rspOf m0) i from rfl, this]
    have hk := h.cut.m.known ⟨0, 608, 8, .var 16⟩ (by decide) i hi
    have hk : st1.data.dmem.get? ((Tag2.dq.envAt k g st1.data).base 0 + BitVec.ofNat 64 (608 + i)) =
      some (NativeRustcX64.Sym.byteOf (g 16) i) := hk
    rw [b0, e, h.cut.fixed.ret] at hk
    refine hk.trans (get?_of_word (d := d1) (a := rspOf m0) (fun j hj => ?_) hi).symm
    refine (stack_ok (m0 := { m0 with dmem := d1 }) hC (a := rspOf m0 + BitVec.ofNat 64 j) ?_).1
    obtain ⟨hS0, hS1⟩ := h.site.ctx.stack
    have hlo := rsp_sub (x := rspOf m0) hS0
    have hat := Sym.toNat_add_ofNat (rspOf m0) j (by omega)
    show InRange (rspOf m0 - BitVec.ofNat 64 S) (S + 8) _
    rw [inRange_iff (by omega)]
    omega
  · have hr := h.cut.m.regs
    have hv : ∀ (r : Reg64) (j : Nat), r ∈ [Reg64.rbx, .rbp, .r13, .r15] → Tag2.dq.S.reg r = some (.var j) → j ≠ 57 →
        reg st.data r = (Sym.var j).eval (Tag2.t0.envAt k (gE g) st.data) := fun r j h1 h2 h3 => by
      show _ = gE g j
      rw [R.regs r h1, show reg st1.data r = _ from hr r _ h2]
      exact (ite_eq_right h3).symm
    simp only [Tag2.t0, Tag2.mt, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · show rspOf st.data = (Tag2.t0.envAt k (gE g) st.data).base 0 + BitVec.ofInt 64 8
      rw [hb 0 (by decide), b0]
      exact R.rsp
    · exact hv .rbx 54 (by simp) (by decide +kernel) (by decide)
    · exact hv .rbp 55 (by simp) (by decide +kernel) (by decide)
    · exact hv .r13 24 (by simp) (by decide +kernel) (by decide)
    · exact hv .r15 70 (by simp) (by decide +kernel) (by decide)
  · exact ite_eq_right (by simpa using hj)
  · have hck : ∀ w ∈ Tag2.t0.words, w ∈ Tag2.dq.words → (w.r = 0 ∧ ((List.range w.n).all fun i =>
        decide (8 ≤ w.off + i) && decide (w.off + i < 616) && offBr2 (w.off + i)) = true) ∨
        (w.r = 4 ∧ w.off = 0 ∧ w.n = 8) ∨ (w.r = 5 ∧ w.off = 0 ∧ w.n = 8) := by decide +kernel
    have hg0 := h.site.since.disp.1.2.2
    have hg2 := h2.since.disp.1.2.2
    rcases hck w hw hw' with ⟨e, hk⟩ | ⟨e, e1, e2⟩ | ⟨e, e1, e2⟩
    · have hk := List.all_eq_true.mp hk i (List.mem_range.mpr hi)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
      rw [e, b0]
      exact hoff _ hk.1.1 hk.1.2 hk.2
    · rw [e, b4, e1, Nat.zero_add]
      exact got_same hg0 hg2 (by simp [runtimeSyms]) (by omega)
    · rw [e, b5, e1, Nat.zero_add]
      exact got_same hg0 hg2 (by simp [runtimeSyms]) (by omega)
  · obtain rfl := List.mem_singleton.mp hw
    show st.data.dmem.get? ((Tag2.t0.envAt k (gE g) st.data).base 7 + BitVec.ofNat 64 (0 + i)) =
      some (NativeRustcX64.Sym.byteOf (Kraken.label! "free").toBitVec i)
    rw [b7, Nat.zero_add]
    exact GotSlots.byte h2.since.disp.1.2.2 (by simp [runtimeSyms]) hi
  · simp only [Tag2.t0, Tag2.mt, labs, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact (hb 4 (by decide)).trans b4
    · exact (hb 5 (by decide)).trans b5
    · exact b7
  · obtain rfl := List.mem_singleton.mp hp
    exact free_arg (m := { m0 with dmem := st.data.dmem }) (ex := []) rfl ((hg 17 (by decide)).trans h17)
      ((hg 20 (by decide)).trans h20)

/-- **From 2161 to the return.** -/
theorem fin (hbs : bs = btL cap n ps X g) (hp : Placed code k) (hfree : FreeSpec rt Sr) (hSr : Sr + 608 ≤ S)
    (R : Br2At (h.site.call parts.length) (h.job ev tb) k 2161 0 st1.data st) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      RowsPostOff rt S σ0 T pool wp cell sc N start n lane ps m0 st'.data) st := by
  have hlenR := h.cut.p.1.runs.length_le
  have hcnt := h.arm0.cnt_lt
  have hsz := h.arm0.size
  have hR := h.cut.p.1
  obtain ⟨σ2, ls2, h2, hk2⟩ := h.site.ended (nt := parts.length) (by omega) (X := br2Site) (by decide +kernel) h.out_mem
    (fun i h1 h2 => offBr2_off (by
      have : ∀ i < 8, offBr2 (608 + i) = true := by decide
      have h3 := this (i - 608) (by omega)
      rwa [show 608 + (i - 608) = i by omega] at h3)) R.ended
  have hnd := h.nodup
  simp only [btL, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  obtain ⟨⟨n1, n2, n3, n4⟩, ⟨n5, n6, n7⟩, ⟨n8, n9⟩, n10, -⟩ := hnd
  let bl := Tag2.tlL (g 41) (g 24) X.built X.sub cap ps.length X.tot
  have hsub : ∀ b ∈ bl, b ∈ btL cap n ps X g := fun b hb => by
    simp only [bl, Tag2.tlL, btL, List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
    tauto
  have hbn : bl.Nodup := by
    simp only [bl, Tag2.tlL, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true]
    exact ⟨⟨n2, n3, n4⟩, ⟨n8, n9⟩, n10⟩
  have hoB : outB n ps.length g ∈ btL cap n ps X g := List.mem_cons_of_mem _ List.mem_cons_self
  have hoN : outB n ps.length g ∉ bl := fun hb => by
    simp only [bl, Tag2.tlL, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with hb | hb | hb | hb
    · exact n1 hb.symm
    · exact n5 hb
    · exact n6 hb
    · exact n7 hb
  have hF := h2.freePre h.arm0 hsub hbn
  have hc : Std1 Tag2.dq = true := by decide +kernel
  have hrg := fun i (hi : i < 7) => region1_eq (m0 := { m0 with dmem := d1 }) h.cut hc hi
  have hG : GotG { m0 with dmem := st.data.dmem } (gE g) :=
    ⟨congrArg Prod.fst (Option.some.inj (show some (g 18, 8) = some (gotAddr "malloc", 8) from hrg 4 (by decide))),
      congrArg Prod.fst (Option.some.inj (show some (g 19, 8) = some (gotAddr "memcpy", 8) from hrg 5 (by decide))),
      congrArg Prod.fst (Option.some.inj (show some (g 20, 8) = some (off (rspOf m0) 8, 8) from hrg 6 (by decide))), rfl⟩
  have hfix := hR.arm.fix
  have hT : Tag2.TlG (gE g) (g 41) (g 24) X.built X.sub ps.length X.tot :=
    ⟨rfl, rfl, hfix (71, X.built) (by simp [Tag2.fixB]), hfix (70, X.sub) (by simp [Tag2.fixB]),
      hfix (72, BitVec.ofNat 64 X.tot) (by simp [Tag2.fixB]), h.cut.p.2.1, h.cut.p.2.2⟩
  have hla2 := h2.since.disp.1.2.1
  have ht0 : 0 < 8 * X.tot := (hla2.2.2 (X.built, 8 * X.tot) (h2.live _ (by simp))).2.2.2.2.1
  have hA := h.at2161 R h2 hF
  refine (Tag2.frees4 hF hp hfree hSr hG hT h.arm0.ps0 (by omega) (by omega) (by have := h.tot_lt; omega) hA).bind
    fun st2 ⟨g2, hA2⟩ => ?_
  refine (Tag2.end4 hF hp hG (out := g 40) (n := n * ps.length) hR.tot rfl (by omega) hA2).mono fun st3 hE => ?_
  obtain ⟨σ3, hrt3, hl3⟩ := hE.rt
  have hl : ∀ b, b ∈ σ3.live ↔ b ∉ bl ∧ b ∈ σ2.live := fun b => by rw [hl3]; exact mem_eraseAll bl (live_nodup hla2)
  have hS : Stretch rt S m0 bl [] σ2 σ3 st.data.dmem st3.data.dmem :=
    { rt := hrt3.1
      thr := hrt3.threads
      own := fun q hq => by
        rcases hrt3.2 q hq with (h | h) | h
        · exact .inl h
        · exact .inr (.inr h)
        · exact .inr (.inl h)
      same := hE.same.mono fun q hq => by
        rcases hq with (hq | hq) | hq | hq | hq | hq
        · exact .inl hq
        · exact .inr (.inr (.inl (.inr hq)))
        · exact .inr (.inl hq)
        · exact .inr (.inr (.inl (.inl hq)))
        · exact absurd hq not_inRegions_nil
        · exact .inr (.inr (.inr hq))
      kept := fun q hq hm => hE.saved.kept.off q hq hm
      still := fun b hb hn => (hl b).mpr ⟨hn, hb⟩
      gone := fun b hb hb' => ((hl b).mp hb').1 hb
      fresh := fun b hb hn => absurd ((hl b).mp hb).2 hn }
  have hs3 := h2.later hsub hS (bs' := [outB n ps.length g]) (fun b hb hn => by
    rw [hbs] at hb
    simp only [btL, bl, Tag2.tlL, List.mem_cons, List.not_mem_nil, or_false] at hb hn ⊢
    tauto) (fun b hb => by cases hb)
  have hs3' : Since rt S σ0 T pool wp cell sc m0 σ3 ls2 [(g 40, 8 * (n * ps.length))] (InRange (reg m0 .rdi) 24)
      st3.data :=
    ⟨hs3.disp, hs3.kept, hs3.same.mono fun q hq => by
      rcases hq with hq | hq | hq
      · exact .inl hq
      · rcases h2.wr q hq with hq | hq | hq | ⟨i, hi, hq⟩
        · exact .inr hq
        · exact .inl (.inr (.inl hq))
        · exact .inl (.inr (.inr (.inl hq)))
        · exact .inl (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr hq⟩)))))
      · exact .inr hq, hs3.new⟩
  have hscr : ∀ q, scratch m0 S q → scratchRet m0 S q := fun q h => by
    unfold scratch at h
    unfold scratchRet
    unfold InRange at *
    omega
  have holive := h2.live _ hoB
  obtain ⟨hm1, hm2, hm3, hm4, hm5, -⟩ := hla2.2.2 _ holive
  -- the output stays
  have hout : ∀ i < 8 * (n * ps.length), st3.data.dmem.get? (g 40 + BitVec.ofNat 64 i) =
      st.data.dmem.get? (g 40 + BitVec.ofNat 64 i) := fun i hi => by
    have hin : InRange (g 40) (8 * (n * ps.length)) (g 40 + BitVec.ofNat 64 i) := inRange_lt hi
    obtain ⟨b1, b2, b3⟩ := h2.blockMine h.arm0 hoB hsub hoN
    have hmi := b2 i hi
    refine hE.same _ fun hq => ?_
    rcases hq with hq | hq | hq | hq | hq
    · exact hmi.2.1 hq
    · refine hmi.2.2.1 ?_
      exact hscr _ hq
    · obtain ⟨j, hj, he⟩ := InRange.exists hq
      have he : g 40 + BitVec.ofNat 64 i = reg m0 .rdi + BitVec.ofNat 64 j := he
      have b1 : NoWrap (g 40) (8 * (n * ps.length)) := b1
      have b3 : Apart (g 40) (8 * (n * ps.length)) (reg m0 .rdi) 24 := b3
      have hnr := (h.arm0.apart (reg m0 .rdi, 24) List.mem_cons_self).1.1
      have e1 := congrArg BitVec.toNat he
      unfold NoWrap at b1 hnr
      unfold Apart at b3
      have hnr : (reg m0 .rdi).toNat + 24 ≤ 2 ^ 64 := hnr
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at e1
      omega
    · exact absurd hq not_inRegions_nil
    · exact not_none_of_some hmi.1 hq
  have hrows := rows_ksAt (N := N) (start := start) (lane := lane) (ps := ps) (n := n) (d := st.data.dmem) (out := g 40) hm2
    (builtJob_rows (maxG := maxG) (m0 := { m0 with dmem := d1 }) h.arm h.start_le h.deep_le h.N_le h.lanes hR.runs h.val_eq R.ended.good)
  have h8 : (g 40).toNat % 8 = 0 := by
    obtain ⟨_, -, -, hnb⟩ := hR.arm.blks
    exact (hnb (outB n ps.length g) (by simp)).2.1
  refine ⟨hE.pc.trans (ProverX64V3Clmul.Runtime.retOf_congr rfl fun i hi => ?_), hE.rsp, ?_⟩
  · -- the return address is the entry's
    have hC0 := h.site.ctx
    have hstk : scratchRet m0 S (rspOf m0 + BitVec.ofNat 64 i) := by
      obtain ⟨hS0, hS1⟩ := hC0.stack
      have hlo := rsp_sub (x := rspOf m0) hS0
      have hat := Sym.toNat_add_ofNat (rspOf m0) i (by omega)
      show InRange _ _ _
      rw [inRange_iff (by omega)]
      omega
    obtain ⟨hm, ho⟩ := stack_ok hC0 hstk
    refine h2.since.same _ fun hq => ?_
    rcases hq with hq | hq
    · exact ret_off h.site.pre h.site.more hC0 hi hq
    · rcases h2.wr _ hq with hq | hq | hq | ⟨j, hj, hq⟩
      · obtain ⟨j, hj, he⟩ := InRange.exists hq
        rw [he] at hstk
        exact (h.arm0.mine h.site.stack (x := (reg m0 .rdi, 24)) List.mem_cons_self hj).2.2.1 hstk
      · exact ho hq
      · exact not_none_of_some hm hq
      · exact h.site.more.dispatch.2.1 _ (Ood.inScratch_regions hj (.inr hq)) hstk
  · refine hs3'.post (fun q hq => .inl hq) hE.saved.regs hE.df hsz hm3 h8 ((hl _).mpr ⟨hoN, holive⟩)
      ((h2.notOld hoB).imp id fun hx => by
        obtain ⟨i, hi, he⟩ := List.mem_map.mp hx
        exact ⟨i, List.mem_range.mp hi, he.symm⟩) (h2.noline _ hoB)
      (fun i hi => ⟨h2.new _ hoB i hi, (h2.block hoB (inRange_lt hi)).2.2.2.2.1⟩)
      ⟨hrows.1, fun j hj => ?_⟩ hE.cap hE.ptr hE.len
    rw [hout j (by rwa [Twiddle.length_flatMap_toBytes, length_rowsOut] at hj)]
    exact hrows.2 j hj

end BtSite

/-- **`rows` of a codeword that is not kept**, from the entry to the return, to a failed allocation or to the C library's `abort`
(a claim on a worker registers a destructor). `kb` and `kl` are
the places of the closure of `Rebuild::run` and of `stage_fill`, `kd` that of the last dispatch's closure. -/
theorem rows_rebuilt {ka kf kr kb kl kd N0 Sd Sc : Nat} (hp : Placed code k) (hmal : MallocSpec rt Sr)
    (hfree : FreeSpec rt Sr) (hres : ReserveStopFor AllocAbort pcsReserveSym 48 8 rt Sr) (hSr : Sr + 608 ≤ S)
    (hnext : NextSpec rt Sn) (hSn : Sn + 608 ≤ S) (hE : RowsEnv rt S cell (sc.tbs 0) sc.off ka kf kr N0 Sd Sc)
    (hkb : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.RunClosure02.code kb)
    (hkl : NativeRustcX64.Placed ProverX64V3Clmul.Ntt.StageFill.code kl)
    (hent : Kraken.label! runSite.tramp = Host.addrOf (kb + 0))
    (hkd : NativeRustcX64.Placed (ProverX64V3Clmul.Ntt.BuiltRows.Arm.built).code kd)
    (hent2 : Kraken.label! br2Site.tramp = Host.addrOf (kd + 0)) (hb1 : rt.budget + 448 ≤ Sd)
    (hb2 : rt.budget + N0 + 368 ≤ Sd) (hb3 : 504 ≤ Sd)
    (hpre : RowsPre rt S σ0 T pool wp cell sc N start n lane msg ps m0) (hmore : RowsMore S σ0 T pool wp sc N n ps m0)
    (h2 : UsizeAt m0.dmem (reg m0 .rdx) 2)
    (hok : ∀ deep maxG nl, Rebuilt rt S σ0 N start deep maxG nl n lane msg ps m0 →
      RebuildOk N start deep maxG nl n msg.length) :
    Eventually (step1 Host.exe) (fun st => (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      RowsPostOff rt S σ0 T pool wp cell sc N start n lane ps m0 st.data) ∨ MemoryAbort st) ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨deep, maxG, nl, hW⟩ := Rebuilt.of_pre hpre hmore h2
  have hN : ∃ ev tb, NttAt m0.dmem (reg m0 .rsi) ev tb N := by
    obtain ⟨-, -, -, -, ev, tb, hN, -⟩ := hpre
    exact ⟨ev, tb, hN⟩
  obtain ⟨ev, tb, hN⟩ := hN
  refine (rebuild_site hp hmal hres hSr hnext hSn hpre hmore hW (hok _ _ _ hW)).bind fun st1 h1 => ?_
  rcases h1 with h1 | ⟨L, cap, cs, g, σ, h1⟩
  · exact .done _ (.inr (.inl h1))
  refine (built_site hp hmal hfree hres hSr hN hE hkb hkl hent hb1 hb2 hb3 h1).bind fun st2 h2 => ?_
  rcases h2 with h2 | ⟨σf, d1, X, val, cap, parts, ls, bs, W, g, σ, h2, hbs⟩
  · exact .done _ (.inr h2)
  refine (h2.run hp hN hE hkd hent2).bind fun st3 h3 => ?_
  rcases h3 with h3 | h3
  · exact .done _ (.inr h3)
  exact (h2.fin hbs hp hfree hSr h3).mono fun _ => .inl

end

#guard_axioms rows_rebuilt

end

end ProverAsm.Commit.X64.Rows
