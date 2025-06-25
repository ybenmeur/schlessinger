import Mathlib.Order.Hom.Basic

variable {α β : Type*} [Preorder α] [Preorder β]

namespace OrderIso

protected theorem acc_iff (e : α ≃o β) (a : α) : Acc (· < ·) a ↔ Acc (· < ·) (e a) :=
  ⟨fun h ↦ e.symm.toOrderEmbedding.acc (e a) (by simpa using h),
    fun h ↦ e.toOrderEmbedding.acc a h⟩

protected theorem acc_iff_symm (e : α ≃o β) (b : β) : Acc (· < ·) b ↔ Acc (· < ·) (e.symm b) :=
  ⟨fun h ↦ e.toOrderEmbedding.acc (e.symm b) (by simpa using h),
    fun h ↦ e.symm.toOrderEmbedding.acc b h⟩

protected theorem wellFounded_congr (e : α ≃o β) :
    WellFounded ((· < ·) : α → α → Prop) ↔ WellFounded ((· < ·) : β → β → Prop) :=
  ⟨e.symm.toOrderEmbedding.wellFounded, e.toOrderEmbedding.wellFounded⟩

protected theorem isWellOrder_congr (e : α ≃o β) : IsWellOrder α (· < ·) ↔ IsWellOrder β (· < ·) :=
  ⟨fun _ ↦ e.symm.toOrderEmbedding.isWellOrder, fun _ ↦ e.toOrderEmbedding.isWellOrder⟩


/-- A preorder which embeds into a well-founded preorder is itself well-founded. -/
protected theorem wellFoundedLT_congr (e : α ≃o β) : WellFoundedLT α ↔ WellFoundedLT β :=
  ⟨fun _ ↦ e.symm.toOrderEmbedding.wellFoundedLT, fun _ ↦ e.toOrderEmbedding.wellFoundedLT⟩

/-- A preorder which embeds into a preorder in which `(· > ·)` is well-founded
also has `(· > ·)` well-founded. -/
protected theorem wellFoundedGT_congr (e : α ≃o β) : WellFoundedGT α ↔ WellFoundedGT β :=
  ⟨fun _ ↦ e.symm.toOrderEmbedding.wellFoundedGT, fun _ ↦ e.toOrderEmbedding.wellFoundedGT⟩
