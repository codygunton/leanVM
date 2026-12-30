module

public import ProverAsm.Runtime.X64.PoolInit.TurnFirst
public import ProverAsm.Runtime.X64.Spawn.NameFormat

/-!
# The name's text (x86-64)

`name_call`: `format_inner`'s call in a turn of the spawn loop (`NameCall`), from its contract at the template `parallel-{}`
(`NameFormatSpec`) and the image's bytes that it reads (`NameText`).
-/

namespace ProverAsm.Runtime.X64.PoolInit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk
open ProverAsm.Runtime.Topo ProverAsm.Runtime.Spawn
open ProverX64V3Clmul.Pool.ParallelPoolClosure02

@[expose] public section

/-- **What the name's text takes of the image**: the template's bytes and the formatter's constants, read-only. -/
structure NameText [Kraken.Labels] (Sc : Nat) (σ : RtState) (c P tb : BitVec 64) (m : MachineData) : Prop where
  template : ReadOnly Sc σ c P tb m (addrOf poolNameTemplateLabel, 12)
  bytes : BytesAt m.dmem (addrOf poolNameTemplateLabel) (fmtTemplate namePieces)
  regions : ∀ r ∈ fmtConstRegions, ReadOnly Sc σ c P tb m r
  consts : FmtConstsAt m.dmem

end

public section

variable [Host] {k : Nat} {rt : Runtime} {Sc : Nat} {σ σ1 : RtState} {c P tb p wp : BitVec 64} {off T i : Nat}
  {tbs : Nat → BitVec 64} {m d : MachineData} {Bs R : List Topo.Blk}

omit [Host] in
/-- Read-only bytes, during the turn. -/
theorem TurnAt.ro_text [Kraken.Labels] (hi : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs Bs R d) {a : BitVec 64} {n : Nat}
    {bs : List UInt8} (hr : ReadOnly Sc σ c P tb m (a, n)) (hn : bs.length = n) (hb : BytesAt m.dmem a bs) :
    BytesAt d.dmem a bs := fun j hj ↦ by
  have h1 : a.toNat + n ≤ 2 ^ 64 := hr.2.1
  rw [hi.ro_keep hr (inRange_ofNat (hn ▸ hj) (by omega))]
  exact hb j hj

/-- **`format_inner`'s call in a turn.** -/
theorem name_call {E : MachineState → Prop} (hA : ∀ st, AllocStop st → E st) (hf : NameFormatSpec rt Sc) (hx : NameText Sc σ c P tb m)
    (h : ClosurePre rt Sc σ c P T m)
    (hs : SpawnReady Sc σ c P tb m) : NameCall k rt Sc σ c P tb off T m p wp E := by
  intro i σ1 tbs R st a
  have hi0 : TurnAt rt Sc σ c P tb off T m p wp i σ1 tbs ([] ++ []) R st.data := a.turn
  have hfo := a.turn.frame_out h a.rsp (o := 224) (n := 24) (by decide) (by decide) (by decide)
  have hap : ∀ o n, 0 < n → o + n ≤ 744 → o + n ≤ 224 ∨ 248 ≤ o →
      Apart (fb m + BitVec.ofNat 64 224) 24 (fb m + BitVec.ofNat 64 o) n := fun o n h0 hn ho ↦
    apart_of_inRange (by decide) h0 (fb_part h.rtp (by decide)) (fb_part h.rtp hn) fun q hq hq' ↦ by
      have e1 := (fb_in h.rtp (o := 224) (n := 24) (by decide) (by decide)).1 hq
      have e2 := (fb_in h.rtp hn (by omega)).1 hq'
      omega
  have hro : ∀ r, ReadOnly Sc σ c P tb m r → CallerBytes σ1 Sc st.data r.1 r.2 ∧
      Apart (fb m + BitVec.ofNat 64 224) 24 r.1 r.2 := fun r hr ↦
    ⟨a.turn.ro_bytes h a.rsp hr, (ro_apart h hs hr).1 224 24 (by decide) (by decide)⟩
  have hcd := hx.regions (addrOf fmtDigitsLabel, 200) (by simp [fmtConstRegions])
  have hcv := hx.regions (addrOf strWriteVtLabel, 32) (by simp [fmtConstRegions])
  have hnv : (addrOf strWriteVtLabel).toNat + 32 ≤ 2 ^ 64 := hcv.2.1
  have hev : (fb m + BitVec.ofNat 64 248).toNat % 2 = 0 := by
    have h1 := h.rtp.1.1
    have h2 := h.rtp.1.2.1
    have h3 := h.al
    rw [ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (by rw [fb_toNat h.rtp]; omega), fb_toNat h.rtp]
    omega
  refine (call_or_stop ((hf σ1 i (fb m + BitVec.ofNat 64 48)).weaken hA) a.pc ⟨a.turn.entry (take := []) h hs a.rsp,
    by rw [a.rdi]; exact hfo, by rw [a.rdx]; exact hev,
    by rw [a.rsi]; exact a.turn.ro_text hx.template (by decide) hx.bytes, ⟨?_, ?_, a.words (48, i) (by simp)⟩,
    ⟨a.turn.ro_text hcd fmtDigits_length hx.consts.1, hx.consts.2.of_agree fun j hj ↦ ?_⟩, fun r hr ↦ ?_⟩).mono
    fun st' h' ↦ ?_
  · rw [a.rdx]
    exact a.words (248, (fb m + BitVec.ofNat 64 48).toNat) (by simp)
  · rw [a.rdx, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add]
    exact a.words (256, (addrOf usizeFmtLabel).toNat) (by simp)
  · refine a.turn.ro_keep hcv ?_
    rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, addr_add]
    exact inRange_ofNat (show 24 + j < 32 by omega) (by omega)
  · rw [a.rdi]
    simp only [List.mem_cons] at hr
    rcases hr with rfl | rfl | rfl | hr
    · rw [a.rsi]
      exact hro _ hx.template
    · rw [a.rdx]
      exact ⟨(a.turn.frame_out h a.rsp (o := 248) (n := 16) (by decide) (by decide) (by decide)).1,
        hap 248 16 (by decide) (by decide) (.inr (by decide))⟩
    · exact ⟨(a.turn.frame_out h a.rsp (o := 48) (n := 8) (by decide) (by decide) (by decide)).1,
        hap 48 8 (by decide) (by decide) (.inl (by decide))⟩
    · exact hro r (hx.regions r hr)
  rcases h' with ⟨hpc', hr', σ2, q, cap, n, he, -, -, hv, hn63, hnz⟩ | h'
  · rw [a.rdi] at he hv
    have hG : ∀ q, InRange (fb m + BitVec.ofNat 64 224) 24 q → TurnW Sc tb m q := fun q hq ↦
      frame_turnW h (by decide) (by decide) (by decide) hq
    obtain ⟨R', ht⟩ := hi0.call h hs a.rsp he hG fun _ _ ↦ not_inBlks_nil
    refine .inr ⟨hpc'.trans a.ret, by rw [hr', a.rsp], (he.post.1.1 .r13 rfl).trans a.r13,
      (he.post.1.1 .r14 rfl).trans a.r14, (show WordAt st.data.dmem (fb m + BitVec.ofNat 64 48) 8 i from
        a.words (48, i) (by simp)).of_agree fun j hj ↦ ?_,
      a.vals.keep fun q hq ↦ hi0.std_keep h hs a.rsp he hq.std fun hc ↦
        frame_std h hs (o := 224) (n := 24) (by decide) (by decide) hc hq.std, σ2, R', q, cap, n, hv, hn63, hnz, ht⟩
    have hq : InRange (fb m + BitVec.ofNat 64 48) 8 (fb m + BitVec.ofNat 64 48 + BitVec.ofNat 64 j) :=
      inRange_ofNat hj (by omega)
    refine hi0.frame_keep h a.rsp he (by rw [addr_add]; exact inRange_ofNat (by omega) (by omega)) fun hc ↦ ?_
    have e1 := (fb_in h.rtp (o := 48) (n := 8) (by decide) (by decide)).1 hq
    have e2 := (fb_in h.rtp (o := 224) (n := 24) (by decide) (by decide)).1 hc
    omega
  · exact .inl h'

end

#guard_axioms name_call

end ProverAsm.Runtime.X64.PoolInit
